#include "libretro.h"
#include "libretro_core_options.h"
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <stdlib.h>
#include <stdio.h>
#include <algorithm>
#include <sstream>
#include <string>

#include <streams/file_stream.h>
#include <file/file_path.h>
#include <compat/strl.h>
#include <retro_miscellaneous.h>

#include "../source/core/api/NstApiMachine.hpp"
#include "../source/core/api/NstApiEmulator.hpp"
#include "../source/core/api/NstApiVideo.hpp"
#include "../source/core/api/NstApiCheats.hpp"
#include "../source/core/api/NstApiSound.hpp"
#include "../source/core/api/NstApiInput.hpp"
#include "../source/core/api/NstApiCartridge.hpp"
#include "../source/core/api/NstApiUser.hpp"
#include "../source/core/api/NstApiFds.hpp"
#include "../source/core/api/NstApiNsf.hpp"
#include "../source/core/api/NstApiMemory.hpp"

#include "../source/core/NstMachine.hpp"

#include "nesfont.h"
#include "nstdatabase.hpp"
#include "palettes.hpp"

#define NST_VERSION "2.0.0"

#define ASPECT_NTSC (8.0 / 7.0)
#define ASPECT_PAL (7375000.0 / 5320342.5)
#define SAMPLERATE 48000

#define RETRO_DEVICE_AUTO RETRO_DEVICE_JOYPAD
#define RETRO_DEVICE_GAMEPAD RETRO_DEVICE_SUBCLASS(RETRO_DEVICE_JOYPAD, 0)
#define RETRO_DEVICE_ARKANOID RETRO_DEVICE_SUBCLASS(RETRO_DEVICE_MOUSE, 0)
#define RETRO_DEVICE_ZAPPER RETRO_DEVICE_SUBCLASS(RETRO_DEVICE_POINTER, 0)

using namespace Nes;

static retro_log_printf_t log_cb;
static retro_video_refresh_t video_cb;
static retro_audio_sample_t audio_cb;
static retro_audio_sample_batch_t audio_batch_cb;
static retro_environment_t environ_cb;
static retro_input_poll_t input_poll_cb;
static retro_input_state_t input_state_cb;

#ifdef _3DS
extern "C" void* linearMemAlign(size_t size, size_t alignment);
extern "C" void linearFree(void* mem);
#endif
static uint32_t* video_buffer = NULL;
static uint32_t* widescreen_buffer = NULL;
static unsigned widescreen_buffer_width;
static const double widest_aspect_ratio = 32.0 / 9.0;
/* Allow for the widest ratio at full height with the narrowest output pixels:
 * the NTSC aspect correction (8/7) on the Blargg filter output (3/7). */
static const unsigned widescreen_max_width =
   static_cast<unsigned>(ceil(Api::Video::Output::HEIGHT * widest_aspect_ratio / (ASPECT_NTSC * 3.0 / 7.0)));
static double widescreen_aspect_ratio;
static unsigned widescreen_border_brightness = 50;

static int16_t audio_buffer[(SAMPLERATE / 50) << 1];
static int16_t audio_stereo_buffer[(SAMPLERATE / 50) << 1];
static Api::Emulator emulator;
static Api::Machine *machine;
static Api::Fds *fds;
static char g_basename[256];
static char g_rom_dir[256];
static char *g_save_dir;
static char samp_dir[PATH_MAX_LENGTH];
static unsigned blargg_ntsc;
static bool fds_auto_insert;
static int arkanoid_paddle_min = 0;
static int arkanoid_paddle_max = 255;
static int overscan_v_top, overscan_v_bottom;
static int overscan_h_left, overscan_h_right;
static bool libretro_supports_option_categories = false;
static unsigned aspect_ratio_mode;
static unsigned tpulse; // A/B Button turbo pulse width in frames

static unsigned char tstate[4] = { 2, 2, 2, 2 }; // A/B Button turbo pulse width counter 0 => lo, !0 => hi, in range [0, tpulse]
static int cur_x = 0; // Absolute x coordinate of zapper/arkanoid in pixels
static int cur_y = 0; // Absolute y coordinate of zapper          in pixels
static unsigned char prevL = false; // => L Button is held; controls famicon disc drive
static unsigned char prevR = false; // => R Button is held; controls famicon disc drive
static const int tracked_input_state_size_bytes = 12; // 8 tracked-input bytes + 4 reserved bytes (formerly an audio pacing accumulator)
static size_t state_size = 0;

static enum {
   SHOW_CROSSHAIR_DISABLED,
   SHOW_CROSSHAIR_OFF,
   SHOW_CROSSHAIR_ON,
} show_crosshair;

static unsigned libretro_msg_interface_version = 0;
static bool libretro_supports_bitmasks = false;
static bool show_advanced_av_settings = true;

int16_t video_width = Api::Video::Output::WIDTH;

static Api::Video::Output *video;
static Api::Sound::Output *audio;
static Api::Input::Controllers *input;
static Api::Machine::FavoredSystem favsystem;

/* The system is only read while the image is being parsed, so changing it
 * means building the image again.  Keep the bytes for that: info->data is
 * only guaranteed for the duration of retro_load_game(). */
static Api::Machine::FavoredSystem loadedsys = Api::Machine::FAVORED_NES_NTSC;
static bool loadedforced = false;
static std::string rom_buf;
static int forcesys;

static void *sram;
static unsigned long sram_size;

/* Memory map handed to the frontend.  The core enumerates what the running
 * machine actually holds, so cartridge RAM is published whether or not the
 * board has a battery - most MMC3 carts have 8k at $6000 and no battery.
 *
 * Descriptor lookup in both RetroArch and rcheevos matches on start/select
 * and ignores the address space name, so PPU-side blocks are lifted above
 * the 6502's 64k rather than left to collide with cartridge addresses.
 * fceumm does the same thing with the same bit. */
#define PPU_BIT ((size_t)1 << 31)

/* OAM answers to neither bus; parked past the PPU window so it still has a
 * unique address to be looked up by. */
#define OAM_BASE 0x4000

#define MAX_MEMORY_DESCRIPTORS 48
static struct retro_memory_descriptor memory_descriptors[MAX_MEMORY_DESCRIPTORS];
static struct retro_memory_map memory_map;
static bool is_pal;
static bool is_nsf;
static byte custpal[64*3];

/* A frame spans a fractional number of samples - 798.68... for NTSC,
 * 959.87... for PAL/Dendy at 48 kHz - so no whole-numbered request can
 * ever be filled exactly.  Api::Sound::Output::length[] is in/out: ask
 * for the rounded-up whole count and the core reports back how many it
 * actually wrote, carrying the remainder in its own ring buffer.  Ask
 * for the same figure the JG port does, SAMPLERATE / (unsigned)fps, and
 * submit whatever comes back - 798 or 799 (959 or 960).  The request is
 * only an upper bound, so it doubles as the buffer capacity. */
static unsigned audio_spf;

static enum {
   FDS_SAVEFILE_SAV_UPS = 0,
   FDS_SAVEFILE_UPS,
   FDS_SAVEFILE_IPS,
} fds_savefile_format;
static bool fds_sav_extension;
static bool fds_ups_extension;
static bool fds_ips_extension;
static bool fds_patch_format_ups;
static bool fds_patch_format_ips;

int crossx = 0;
int crossy = 0;

#define CROSSHAIR_SIZE 3

void draw_crosshair(int x, int y)
{
   uint32_t w = 0xFFFFFFFF;
   uint32_t b = 0x00000000;
   if (blargg_ntsc)
      x *= 2.36;

   for (int i = MAX(-CROSSHAIR_SIZE, -x); i <= MIN(CROSSHAIR_SIZE, video_width - 1 - x); i++) {
     video_buffer[video_width * y + x + i] = i % 2 == 0 ? w : b;
   }

   for (int i = MAX(-CROSSHAIR_SIZE, -y); i <= MIN(CROSSHAIR_SIZE, 239 - y); i++) {
     video_buffer[video_width * (y + i) + x] = i % 2 == 0 ? w : b;
   }
}

/* NSF player.
 *
 * A sound file drives no PPU, so Machine::Execute() leaves the video
 * output untouched and the frontend owns the screen.  This draws the
 * same player the JG port does: header text near the top, a waveform
 * scope over the middle third, and the transport legend at the bottom.
 *
 * The text is only redrawn on an Nsf::Event, so it has to survive in
 * video_buffer between frames.  That holds because nothing else writes
 * the buffer in NSF mode and check_variables() pins the frame to a
 * plain 256x240 - see the is_nsf branches there.  The scope band is
 * repainted every frame. */

#define NSF_TEXT_COLOR  0x00d45500  /* Jolly Good Orange, as in the JG port */
#define NSF_SCOPE_TOP   80
#define NSF_SCOPE_ROWS  100
#define NSF_SCOPE_BG    0x0f0f0f0f
#define NSF_SCOPE_FG    0x00ffffff

static int16_t nsf_prev_buttons;

static void nsf_draw_text(int xo, int yo, const char *text)
{
   int x, y;
   int xoffset = xo;
   int yoffset = yo;
   size_t c;

   if (!text)
      return;

   for (c = 0; text[c]; c++)
   {
      const uint8_t *bitmap;

      if (text[c] == '\n')
      {
         yoffset += 8;
         xoffset  = xo;
         continue;
      }

      /* Header strings come straight out of the file and are not
       * guaranteed to be ASCII; the font only covers U+0000..U+007F, so
       * anything above that is folded rather than read past the end. */
      bitmap = &nesfont[(text[c] & 0x7f) << 3];

      if (xoffset + 8 > video_width || yoffset + 8 > Api::Video::Output::HEIGHT)
         continue;

      for (x = 0; x < 8; x++)
         for (y = 0; y < 8; y++)
            video_buffer[((y + yoffset) * video_width) + x + xoffset] =
               (bitmap[y] & (1 << x)) ? NSF_TEXT_COLOR : 0x00000000;

      xoffset += 8;
   }
}

/* Repaint the scope band from the samples the frame just produced.
 * Takes the real count rather than a nominal samples-per-frame: the
 * core reports what it wrote and the tail of the buffer beyond that is
 * last frame's audio. */
static void nsf_draw_scope(unsigned samples)
{
   uint32_t *scope = video_buffer + (video_width * NSF_SCOPE_TOP);
   const int16_t *abuf = audio_buffer;
   int lastval = 0;
   int i;

   memset(scope, 0x0f, video_width * NSF_SCOPE_ROWS * sizeof(uint32_t));

   if (samples < 2)
      return;

   for (i = 0; i < video_width; i++)
   {
      double pos   = (i * (double)samples) / video_width;
      unsigned idx = (unsigned)pos;
      double frac  = pos - idx;
      int samp, val;

      if (idx + 1 < samples)
         samp = (int)(abuf[idx] * (1.0 - frac) + abuf[idx + 1] * frac);
      else
         samp = abuf[samples - 1];

      /* Full scale spans the band exactly: -32768 is the bottom row,
       * +32767 the top, so nothing can land outside the region cleared
       * above and leave a pixel behind. */
      val = (NSF_SCOPE_ROWS - 1) -
         (((samp + 32768) * (NSF_SCOPE_ROWS - 1)) / 65535);

      scope[i + (video_width * val)] = NSF_SCOPE_FG;

      /* Connect the dots with Bresenham's line generation algorithm */
      if (i)
      {
         int x0 = i - 1, x1 = i;
         int y0 = lastval, y1 = val;
         int dx = abs(x1 - x0), sx = x0 < x1 ? 1 : -1;
         int dy = -abs(y1 - y0), sy = y0 < y1 ? 1 : -1;
         int err = dx + dy;
         int e2 = 0;

         for (;;)
         {
            scope[(video_width * y0) + x0] = NSF_SCOPE_FG;
            if (x0 == x1 && y0 == y1)
               break;

            e2 = 2 * err;

            if (e2 >= dy)
            {
               err += dy;
               x0  += sx;
            }

            if (e2 <= dx)
            {
               err += dx;
               y0  += sy;
            }
         }
      }

      lastval = val;
   }
}

static void nsf_draw_screen(void)
{
   Api::Nsf nsf(emulator);
   std::ostringstream oss;

   memset(video_buffer, 0x00,
      Api::Video::Output::NTSC_WIDTH * Api::Video::Output::HEIGHT * sizeof(uint32_t));

   nsf_draw_text(8, 16, nsf.GetName());
   nsf_draw_text(8, 32, nsf.GetCopyright());
   nsf_draw_text(8, 48, nsf.GetArtist());

   oss << nsf.GetCurrentSong() + 1 << " / " << nsf.GetNumSongs();
   nsf_draw_text(8, 64, oss.str().c_str());

   nsf_draw_text(8, 192,
      "Play: A Button\nStop: B Button\nPrev: Left\nNext: Right");
}

static void NST_CALLBACK nsf_event_callback(Api::Nsf::UserData data, Api::Nsf::Event evt)
{
   /* Play and stop are handled by discarding the frame's samples in
    * retro_run() rather than by Sound::Mute().  Muting drives the APU
    * inaudible, which makes Apu::EndFrame() skip FlushSound() entirely
    * - length[0] would come back holding the request instead of a real
    * count and the frontend would resubmit a stale frame forever. */
   (void)data;
   (void)evt;
   nsf_draw_screen();
}

static void load_wav(const char* sampgame, Api::User::File& file)
{
   char game_dir[PATH_MAX_LENGTH];
   char samp_path[PATH_MAX_LENGTH];
   char samp_name[16];
   int64_t length = 0;
   int blockalign = 0;
   int numchannels = 0;
   int bitspersample = 0;
   char fmt[4] = { 0x66, 0x6d, 0x74, 0x20};
   char subchunk2id[4] = { 0x64, 0x61, 0x74, 0x61};
   char *wavfile = NULL;
   char *dataptr;

   fill_pathname_join(game_dir, samp_dir, sampgame, sizeof(game_dir));
   /* sprintf rather than snprintf: newlib hides the C99 snprintf
    * declaration under -std=c++98 (psl1ght).  Bounded by construction:
    * "%02u.wav" of a 32-bit unsigned is at most 10 + 4 characters,
    * 15 bytes with the terminator, and samp_name holds 16. */
   sprintf(samp_name, "%02u.wav", file.GetId());
   fill_pathname_join(samp_path, game_dir, samp_name, sizeof(samp_path));
   if (log_cb)
      log_cb(RETRO_LOG_INFO, "samp_path: %s\n", samp_path);

   if (!filestream_read_file(samp_path, (void**)&wavfile, &length))
      return;

   /* Smallest valid file: 44 byte canonical header plus sample data.
    * Check to see if it has a valid header */
   if (length > 44 &&
         memcmp(&wavfile[0x00], "RIFF", 4) == 0 &&
         memcmp(&wavfile[0x08], "WAVE", 4) == 0 &&
         memcmp(&wavfile[0x0c], &fmt, 4) == 0 &&
         memcmp(&wavfile[0x24], &subchunk2id, 4) == 0)
   {
      /* Load the sample into the emulator */
      dataptr = &wavfile[0x2c];
      blockalign = wavfile[0x21] << 8 | wavfile[0x20];
      numchannels = wavfile[0x17] << 8 | wavfile[0x16];
      bitspersample = wavfile[0x23] << 8 | wavfile[0x22];
      if (blockalign > 0)
         file.SetSampleContent(dataptr, (length - 44) / blockalign, 0, bitspersample, 44100);
   }

   free(wavfile);
}

static void display_msg(enum retro_log_level level, unsigned duration, const char *str)
{
   if (!environ_cb)
      return;

   if (libretro_msg_interface_version >= 1)
   {
      struct retro_message_ext msg;
      unsigned priority;

      switch (level)
      {
         case RETRO_LOG_ERROR:
            priority = 5;
            break;
         case RETRO_LOG_WARN:
            priority = 4;
            break;
         case RETRO_LOG_INFO:
            priority = 3;
            break;
         case RETRO_LOG_DEBUG:
         default:
            priority = 1;
            break;
      }

      msg.msg      = str;
      msg.duration = duration;
      msg.priority = priority;
      msg.level    = level;
      msg.target   = RETRO_MESSAGE_TARGET_OSD;
      msg.type     = RETRO_MESSAGE_TYPE_NOTIFICATION_ALT;
      msg.progress = -1;

      environ_cb(RETRO_ENVIRONMENT_SET_MESSAGE_EXT, &msg);
   }
   else
   {
      float fps       = is_pal ? 50 : 60;
      unsigned frames = (unsigned)(((float)duration * fps / 1000.0f) + 0.5f);
      struct retro_message msg;

      msg.msg    = str;
      msg.frames = frames;

      environ_cb(RETRO_ENVIRONMENT_SET_MESSAGE, &msg);
   }
}

static void NST_CALLBACK file_io_callback(void*, Api::User::File &file)
{
   const void *addr;
   unsigned long addr_size;

   switch (file.GetAction())
   {
      case Api::User::File::LOAD_SAMPLE_MOERO_PRO_YAKYUU:
         load_wav("moepro", file); break;
      case Api::User::File::LOAD_SAMPLE_MOERO_PRO_YAKYUU_88:
         load_wav("moepro88", file); break;
      case Api::User::File::LOAD_SAMPLE_MOERO_PRO_TENNIS:
         load_wav("mptennis", file); break;
      case Api::User::File::LOAD_SAMPLE_TERAO_NO_DOSUKOI_OOZUMOU:
         load_wav("terao", file); break;
      case Api::User::File::LOAD_SAMPLE_AEROBICS_STUDIO:
         load_wav("ftaerobi", file); break;

      case Api::User::File::LOAD_BATTERY:
      case Api::User::File::LOAD_EEPROM:
      case Api::User::File::LOAD_TAPE:
      case Api::User::File::LOAD_TURBOFILE:
         file.GetRawStorage(sram, sram_size);
         break;

      case Api::User::File::SAVE_BATTERY:
      case Api::User::File::SAVE_EEPROM:
      case Api::User::File::SAVE_TAPE:
      case Api::User::File::SAVE_TURBOFILE:
         file.GetContent(addr, addr_size);
         if (addr != sram || sram_size != addr_size)
            if (log_cb)
               log_cb(RETRO_LOG_INFO, "[Nestopia]: SRAM changed place in RAM!\n");
         break;
      case Api::User::File::LOAD_FDS:
         {
            char base[PATH_MAX_LENGTH];
            const char *ext      = "";
            const char *save_dir = (g_save_dir && *g_save_dir)
                  ? g_save_dir : g_rom_dir;
            char *patch_data     = NULL;
            int64_t patch_size   = 0;
            if (fds_sav_extension)
               ext = ".sav";
            else if (fds_ups_extension)
               ext = ".ups";
            else if (fds_ips_extension)
               ext = ".ips";
            fill_pathname_join(base, save_dir, g_basename, sizeof(base));
            strlcat(base, ext, sizeof(base));
            if (log_cb)
               log_cb(RETRO_LOG_INFO, "Want to load FDS savefile using %s extension from: %s\n", ext, base);

            if (!filestream_read_file(base, (void**)&patch_data, &patch_size))
               return;

            {
               std::istringstream in_tmp(
                     std::string(patch_data, (size_t)patch_size),
                     std::istringstream::in | std::istringstream::binary);
               file.SetPatchContent(in_tmp);
            }
            free(patch_data);
         }
         break;
      case Api::User::File::SAVE_FDS:
         {
            char base[PATH_MAX_LENGTH];
            const char *ext      = "";
            const char *save_dir = (g_save_dir && *g_save_dir)
                  ? g_save_dir : g_rom_dir;
            Result result = RESULT_ERR_GENERIC;
            std::ostringstream out_tmp(
                  std::ostringstream::out | std::ostringstream::binary);
            if (fds_sav_extension)
               ext = ".sav";
            else if (fds_ups_extension)
               ext = ".ups";
            else if (fds_ips_extension)
               ext = ".ips";
            fill_pathname_join(base, save_dir, g_basename, sizeof(base));
            strlcat(base, ext, sizeof(base));
            if (log_cb)
               log_cb(RETRO_LOG_INFO, "Want to save FDS savefile using %s extension to: %s\n", ext, base);

            if (fds_patch_format_ups)
               result = file.GetPatchContent(Api::User::File::PATCH_UPS, out_tmp);
            else if (fds_patch_format_ips)
               result = file.GetPatchContent(Api::User::File::PATCH_IPS, out_tmp);

            if (NES_SUCCEEDED(result))
            {
               const std::string patch = out_tmp.str();
               filestream_write_file(base, patch.data(), (int64_t)patch.size());
            }
         }
         break;
      default:
         break;
   }
}

static void check_system_specs(void)
{
   unsigned level = 6;
   environ_cb(RETRO_ENVIRONMENT_SET_PERFORMANCE_LEVEL, &level);
}

void retro_init(void)
{
   struct retro_log_callback log;

   if (environ_cb(RETRO_ENVIRONMENT_GET_LOG_INTERFACE, &log))
      log_cb = log.log;
   else
      log_cb = NULL;

   if (environ_cb(RETRO_ENVIRONMENT_GET_INPUT_BITMASKS, NULL))
      libretro_supports_bitmasks = true;

   environ_cb(RETRO_ENVIRONMENT_GET_MESSAGE_INTERFACE_VERSION,
      &libretro_msg_interface_version);

   check_system_specs();
}

void retro_deinit(void)
{
   libretro_supports_bitmasks = false;
}

unsigned retro_api_version(void)
{
   return RETRO_API_VERSION;
}

void retro_set_controller_port_device(unsigned port, unsigned device)
{
   switch (device)
   {
      case RETRO_DEVICE_AUTO:
         Api::Input(emulator).AutoSelectController(port);
         break;
      case RETRO_DEVICE_NONE:
         Api::Input(emulator).ConnectController(port, Api::Input::UNCONNECTED);
         break;
      case RETRO_DEVICE_GAMEPAD:
         switch (port)
         {
            case 0:
               Api::Input(emulator).ConnectController(port, Api::Input::PAD1);
               break;
            case 1:
               Api::Input(emulator).ConnectController(port, Api::Input::PAD2);
               break;
            case 2:
               Api::Input(emulator).ConnectController(port, Api::Input::PAD3);
               break;
            case 3:
               Api::Input(emulator).ConnectController(port, Api::Input::PAD4);
               break;
         }
         break;
      case RETRO_DEVICE_ARKANOID:
         Api::Input(emulator).ConnectController(port, Api::Input::PADDLE);
         break;
      case RETRO_DEVICE_ZAPPER:
         Api::Input(emulator).ConnectController(port, Api::Input::ZAPPER);
         break;
   }
}

void retro_get_system_info(struct retro_system_info *info)
{
   memset(info, 0, sizeof(*info));
   info->library_name     = "Nestopia";
#ifdef GIT_VERSION
   info->library_version  = NST_VERSION GIT_VERSION;
#else
   info->library_version  = NST_VERSION;
#endif
   info->need_fullpath    = false;
   info->valid_extensions = "nes|fds|unf|unif|nsf";
}

/* An overscan mask is set in PPU pixels.  The NTSC filter emits 7 pixels
 * for every 3 it is given, so a mask has to be scaled by 7/3 to cover
 * the same picture.  The result is rounded, which is why callers scale
 * the total mask in one go rather than each side separately. */
static inline int mask_to_frame(int mask)
{
   return blargg_ntsc ? (mask * 7 + 1) / 3 : mask;
}

/* Dimensions of the picture after applying the overscan mask. */
static inline unsigned get_picture_width(void)
{
   return video_width - mask_to_frame(overscan_h_left + overscan_h_right);
}

static inline unsigned get_frame_height(void)
{
   return Api::Video::Output::HEIGHT - (overscan_v_top + overscan_v_bottom);
}

static double get_picture_aspect_ratio(void)
{
   unsigned w = get_picture_width();
   unsigned h = get_frame_height();
   /* Width of the frame measured in PPU pixels.  A filtered frame is
    * 7/3 as wide as the picture it carries, and 602 of them is 258 PPU
    * pixels: the 256 rendered ones and the two the filter pads the row
    * with.  Measured against a real frame, the centre of PPU pixel x
    * lands at column 2.3334x + 3.8, so taking the width back to PPU
    * pixels this way gives a filtered frame the same pixel aspect as an
    * unfiltered one. */
   double aspect_w = blargg_ntsc ? (w * 3.0) / 7.0 : w;

   switch (aspect_ratio_mode)
   {
      case 1: /* NTSC */
         return (aspect_w * ASPECT_NTSC) / (double)h;
      case 2: /* PAL */
         return (aspect_w * ASPECT_PAL) / (double)h;
      case 3: /* 4:3 */
         return 4.0 / 3.0;
      case 4: /* Uncorrected - square pixels.  A filtered frame is meant
               * to be shown at double vertical resolution, so its width
               * counts half against an unscaled frame height. */
         return (blargg_ntsc ? w / 2.0 : (double)w) / h;
      case 5: /* 5:4 */
         return 5.0 / 4.0;
      default: /* Auto */
         return (aspect_w * (is_pal ? ASPECT_PAL : ASPECT_NTSC)) / (double)h;
   }
}

static unsigned get_border_width(void)
{
   if (!widescreen_aspect_ratio)
      return 0;

   const double extra_width =
      get_picture_width() * (widescreen_aspect_ratio / get_picture_aspect_ratio() - 1.0);
   return extra_width > 0.0 ? static_cast<unsigned>(extra_width / 2.0 + 0.5) : 0;
}

static unsigned get_side_pixel_width(unsigned border)
{
   return blargg_ntsc ? (border * 3 + 6) / 7 : border;
}

static Core::Video::Screen::Pixel* get_side_pixels(unsigned output_width)
{
   /* Two 16-bit side strips share the allocation with the 32-bit output. */
   return reinterpret_cast<Core::Video::Screen::Pixel*>(
      widescreen_buffer + output_width * Api::Video::Output::HEIGHT);
}

void retro_get_system_av_info(struct retro_system_av_info *info)
{
   const retro_system_timing timing = {
      is_pal ? (double)Core::CLK_PAL  / (Core::CLK_PAL_DIV  * (double)Core::PPU_RP2C07_HVSYNC)
             : (double)Core::CLK_NTSC / (Core::CLK_NTSC_DIV * (double)Core::PPU_RP2C02_HVSYNC),
      SAMPLERATE };
   info->timing = timing;

   const unsigned border = get_border_width();
   const retro_game_geometry geom = {
      get_picture_width() + 2 * border,
      get_frame_height(),
      widescreen_max_width,
      Api::Video::Output::HEIGHT,
      border ? widescreen_aspect_ratio : get_picture_aspect_ratio(),
   };
   info->geometry = geom;
}

void retro_set_environment(retro_environment_t cb)
{
   struct retro_vfs_interface_info vfs_iface_info;

   environ_cb = cb;
   libretro_set_core_options(environ_cb,
         &libretro_supports_option_categories);

   vfs_iface_info.required_interface_version = FILESTREAM_REQUIRED_VFS_VERSION;
   vfs_iface_info.iface                      = NULL;
   if (cb(RETRO_ENVIRONMENT_GET_VFS_INTERFACE, &vfs_iface_info))
      filestream_vfs_init(&vfs_iface_info);

   static const struct retro_controller_description port1[] = {
      { "Auto", RETRO_DEVICE_AUTO },
      { "Gamepad", RETRO_DEVICE_GAMEPAD },
      { NULL, 0 },
   };
   static const struct retro_controller_description port2[] = {
      { "Auto", RETRO_DEVICE_AUTO },
      { "Gamepad", RETRO_DEVICE_GAMEPAD },
      { "Arkanoid", RETRO_DEVICE_ARKANOID },
      { "Zapper", RETRO_DEVICE_ZAPPER },
      { NULL, 0 },
   };
   static const struct retro_controller_description port3[] = {
      { "Auto", RETRO_DEVICE_AUTO },
      { "Gamepad", RETRO_DEVICE_GAMEPAD },
      { NULL, 0 },
   };
   static const struct retro_controller_description port4[] = {
      { "Auto", RETRO_DEVICE_AUTO },
      { "Gamepad", RETRO_DEVICE_GAMEPAD },
      { NULL, 0 },
   };

   static const struct retro_controller_info ports[] = {
      { port1, 2 },
      { port2, 4 },
      { port3, 2 },
      { port4, 2 },
      { NULL, 0 },
   };

   environ_cb(RETRO_ENVIRONMENT_SET_CONTROLLER_INFO, (void *)ports);
}

void retro_set_audio_sample(retro_audio_sample_t cb)
{
   audio_cb = cb;
}

void retro_set_audio_sample_batch(retro_audio_sample_batch_t cb)
{
   audio_batch_cb = cb;
}

void retro_set_input_poll(retro_input_poll_t cb)
{
   input_poll_cb = cb;
}

void retro_set_input_state(retro_input_state_t cb)
{
   input_state_cb = cb;
}

void retro_set_video_refresh(retro_video_refresh_t cb)
{
   video_cb = cb;
}

/* An FDS game needs its disk put back in after the machine is reset or
 * power cycled.  The core keeps the same disk current across that, so
 * InsertDisk() on its own is a no-op and the BIOS comes up waiting at the
 * insert screen; ejecting first is what makes it a fresh insertion. */
static void fds_reinsert_disk(void)
{
   if (!fds || !machine || !machine->Is(Nes::Api::Machine::DISK))
      return;

   fds->EjectDisk();

   if (fds_auto_insert)
      fds->InsertDisk(0, 0);
}

void retro_reset(void)
{
   machine->Reset(false);

   fds_reinsert_disk();

   if (is_nsf)
   {
      /* Reset returns to the starting song without raising an event, so
       * the header text has to be repainted by hand. */
      nsf_prev_buttons = 0;
      nsf_draw_screen();
   }
}

typedef struct
{
   unsigned retro;
   unsigned nes;
} keymap;

static enum {
   ARKANOID_DEVICE_MOUSE,
   ARKANOID_DEVICE_POINTER
} arkanoid_device;

static enum {
    ZAPPER_DEVICE_LIGHTGUN,
    ZAPPER_DEVICE_MOUSE,
    ZAPPER_DEVICE_POINTER
} zapper_device;

static keymap bindmap_default[] = {
   { RETRO_DEVICE_ID_JOYPAD_A, Core::Input::Controllers::Pad::A },
   { RETRO_DEVICE_ID_JOYPAD_B, Core::Input::Controllers::Pad::B },
   { RETRO_DEVICE_ID_JOYPAD_X, Core::Input::Controllers::Pad::A },
   { RETRO_DEVICE_ID_JOYPAD_Y, Core::Input::Controllers::Pad::B },
   { RETRO_DEVICE_ID_JOYPAD_SELECT, Core::Input::Controllers::Pad::SELECT },
   { RETRO_DEVICE_ID_JOYPAD_START, Core::Input::Controllers::Pad::START },
   { RETRO_DEVICE_ID_JOYPAD_UP, Core::Input::Controllers::Pad::UP },
   { RETRO_DEVICE_ID_JOYPAD_DOWN, Core::Input::Controllers::Pad::DOWN },
   { RETRO_DEVICE_ID_JOYPAD_LEFT, Core::Input::Controllers::Pad::LEFT },
   { RETRO_DEVICE_ID_JOYPAD_RIGHT, Core::Input::Controllers::Pad::RIGHT },
};

static keymap bindmap_shifted[] = {
   { RETRO_DEVICE_ID_JOYPAD_B, Core::Input::Controllers::Pad::A },
   { RETRO_DEVICE_ID_JOYPAD_Y, Core::Input::Controllers::Pad::B },
   { RETRO_DEVICE_ID_JOYPAD_A, Core::Input::Controllers::Pad::A },
   { RETRO_DEVICE_ID_JOYPAD_X, Core::Input::Controllers::Pad::B },
   { RETRO_DEVICE_ID_JOYPAD_SELECT, Core::Input::Controllers::Pad::SELECT },
   { RETRO_DEVICE_ID_JOYPAD_START, Core::Input::Controllers::Pad::START },
   { RETRO_DEVICE_ID_JOYPAD_UP, Core::Input::Controllers::Pad::UP },
   { RETRO_DEVICE_ID_JOYPAD_DOWN, Core::Input::Controllers::Pad::DOWN },
   { RETRO_DEVICE_ID_JOYPAD_LEFT, Core::Input::Controllers::Pad::LEFT },
   { RETRO_DEVICE_ID_JOYPAD_RIGHT, Core::Input::Controllers::Pad::RIGHT },
};

static keymap *bindmap = bindmap_default;

/* Input snapshot, captured exactly once per retro_run.
 *
 * Nestopia invokes the controller callbacks below from inside
 * emulator.Execute(), once per hardware controller strobe.  A game may
 * strobe zero or several times per frame, so polling and reading the
 * frontend from those callbacks calls retro_input_poll_t an arbitrary
 * number of times per frame and can observe several different input
 * states within a single video frame.  Everything is sampled here
 * instead; the callbacks only consume the snapshot. */
static int16_t pad_state[4];
static int16_t aux_mouse_dx, aux_mouse_dy;
static int16_t aux_mouse_left;
static int16_t aux_pointer_x, aux_pointer_y, aux_pointer_pressed;
static int16_t aux_gun_x, aux_gun_y;
static int16_t aux_gun_trigger, aux_gun_reload, aux_gun_offscreen;

static void update_input_snapshot(void)
{
   unsigned p;

   input_poll_cb();

   for (p = 0; p < 4; p++)
   {
      if (libretro_supports_bitmasks)
         pad_state[p] = input_state_cb(p, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_MASK);
      else
      {
         int16_t ret = 0;
         for (unsigned i = 0; i < (RETRO_DEVICE_ID_JOYPAD_R3 + 1); i++)
            ret |= input_state_cb(p, RETRO_DEVICE_JOYPAD, 0, i) ? (1 << i) : 0;
         pad_state[p] = ret;
      }

      /* A/B turbo cadence advances once per video frame, not once per
       * controller strobe. */
      if (tstate[p]) tstate[p]--; else tstate[p] = tpulse;
   }

   aux_mouse_dx        = input_state_cb(1, RETRO_DEVICE_MOUSE, 0, RETRO_DEVICE_ID_MOUSE_X);
   aux_mouse_dy        = input_state_cb(1, RETRO_DEVICE_MOUSE, 0, RETRO_DEVICE_ID_MOUSE_Y);
   aux_mouse_left      = input_state_cb(1, RETRO_DEVICE_MOUSE, 0, RETRO_DEVICE_ID_MOUSE_LEFT);
   aux_pointer_x       = input_state_cb(1, RETRO_DEVICE_POINTER, 0, RETRO_DEVICE_ID_POINTER_X);
   aux_pointer_y       = input_state_cb(1, RETRO_DEVICE_POINTER, 0, RETRO_DEVICE_ID_POINTER_Y);
   aux_pointer_pressed = input_state_cb(1, RETRO_DEVICE_POINTER, 0, RETRO_DEVICE_ID_POINTER_PRESSED);
   aux_gun_offscreen   = input_state_cb(1, RETRO_DEVICE_LIGHTGUN, 0, RETRO_DEVICE_ID_LIGHTGUN_IS_OFFSCREEN);
   aux_gun_x           = input_state_cb(1, RETRO_DEVICE_LIGHTGUN, 0, RETRO_DEVICE_ID_LIGHTGUN_SCREEN_X);
   aux_gun_y           = input_state_cb(1, RETRO_DEVICE_LIGHTGUN, 0, RETRO_DEVICE_ID_LIGHTGUN_SCREEN_Y);
   aux_gun_trigger     = input_state_cb(1, RETRO_DEVICE_LIGHTGUN, 0, RETRO_DEVICE_ID_LIGHTGUN_TRIGGER);
   aux_gun_reload      = input_state_cb(1, RETRO_DEVICE_LIGHTGUN, 0, RETRO_DEVICE_ID_LIGHTGUN_RELOAD);
}

/* Consume the frame's relative mouse motion exactly once, however many
 * times the game strobes a mouse-driven controller this frame. */
static void take_mouse_delta(int *dx, int *dy)
{
   if (dx) *dx = aux_mouse_dx;
   if (dy) *dy = aux_mouse_dy;
   aux_mouse_dx = 0;
   aux_mouse_dy = 0;
}

/* Rising edges on the transport buttons, taken from the frame's input
 * snapshot.  Nestopia raises the Nsf::Event synchronously from inside
 * these calls, so the screen is redrawn before the frame runs. */
static void nsf_poll_transport(void)
{
   Api::Nsf nsf(emulator);
   int16_t buttons = pad_state[0];
   int16_t pressed = buttons & ~nsf_prev_buttons;
   unsigned numsongs = nsf.GetNumSongs();
   int cursong = nsf.GetCurrentSong();

   nsf_prev_buttons = buttons;

   if (pressed & (1 << RETRO_DEVICE_ID_JOYPAD_A))
      nsf.PlaySong();
   else if (pressed & (1 << RETRO_DEVICE_ID_JOYPAD_B))
      nsf.StopSong();
   else if (pressed & (1 << RETRO_DEVICE_ID_JOYPAD_LEFT))
   {
      if (cursong <= 0)
         nsf.SelectSong(numsongs - 1);
      else
         nsf.SelectPrevSong();
   }
   else if (pressed & (1 << RETRO_DEVICE_ID_JOYPAD_RIGHT))
   {
      if (cursong + 1 >= (int)numsongs)
         nsf.SelectSong(0);
      else
         nsf.SelectNextSong();
   }
}

static void NST_CALLBACK nst_cb_event(void *userdata, Api::User::Event event, const void *data) {
   // Handle special events
   switch (event) {
      case Api::User::EVENT_CPU_JAM:
         if (log_cb)
            log_cb(RETRO_LOG_WARN, "Cpu: Jammed.");
         break;
      case Api::User::EVENT_CPU_UNOFFICIAL_OPCODE:
         if (log_cb)
            log_cb(RETRO_LOG_DEBUG, "Cpu: Unofficial Opcode %s\n", (const char*)data);
         break;
      case Api::User::EVENT_DISPLAY_TIMER:
         display_msg(RETRO_LOG_INFO, 1000, (const char*)data);
         break;
      default: break;
   }
}

static bool NST_CALLBACK gamepad_callback(Api::Base::UserData data, Core::Input::Controllers::Pad& pad, unsigned int port)
{
   bool pressed_l3        = false;

   uint buttons = 0;
   int16_t ret = pad_state[port];

   for (unsigned bind = 0; bind < sizeof(bindmap_default) / sizeof(bindmap[0]); bind++)
      buttons |= (ret & (1 << bindmap[bind].retro)) ? bindmap[bind].nes : 0;
   if (ret & (1 << bindmap[2].retro))
      tstate[port] ? buttons &= ~Core::Input::Controllers::Pad::A : buttons |= Core::Input::Controllers::Pad::A;
   if (ret & (1 << bindmap[3].retro))
      tstate[port] ? buttons &= ~Core::Input::Controllers::Pad::B : buttons |= Core::Input::Controllers::Pad::B;

   pad.buttons = buttons;
   buttons = 0;

   /* Player 0 needs some extra checks */
   if (port == 0)
   {
      pressed_l3       = ret & (1 << RETRO_DEVICE_ID_JOYPAD_L3);
   }

   if (pressed_l3)
      buttons = pad.mic | 0x04;
   pad.mic = buttons;

   return true;
}

/* Absolute input coordinates span the entire frame sent to the frontend. */
static int map_widescreen_x(int x, int min_x, int max_x, int border)
{
   const int width = get_picture_width();
   const int picture_x = (x + 0x7FFF) * (width + 2 * border) / 0xFFFF - border;
   if (picture_x < 0)
      return -1;
   if (picture_x >= width)
      return Api::Video::Output::WIDTH;
   return min_x + picture_x * (max_x - min_x + 1) / width;
}

static bool NST_CALLBACK arkanoid_callback(Api::Base::UserData data, Core::Input::Controllers::Paddle& paddle)
{
   int min_x = overscan_h_left;
   int max_x = 255 - overscan_h_right;

   unsigned int button = 0;

   switch (arkanoid_device)
   {
      case ARKANOID_DEVICE_MOUSE:
      {
         int dx;
         min_x = arkanoid_paddle_min;
         max_x = arkanoid_paddle_max;
         take_mouse_delta(&dx, NULL);
         cur_x += dx;
         button = aux_mouse_left;
         break;
      }
      case ARKANOID_DEVICE_POINTER:
      {
         const int border = get_border_width();
         cur_x = border ? map_widescreen_x(aux_pointer_x, min_x, max_x, border)
                        : (aux_pointer_x + 0x7FFF) * max_x / (0x7FFF * 2);
         button = aux_pointer_pressed;
         break;
      }
   }

   if (cur_x < min_x)
      cur_x = min_x;
   else if (cur_x > max_x)
      cur_x = max_x;
   paddle.x = cur_x;
   paddle.button = button;

   return true;
}

static bool NST_CALLBACK vssystem_callback(Api::Base::UserData data, Core::Input::Controllers::VsSystem& vsSystem)
{
   uint buttons = 0;
   int16_t ret = pad_state[0];

   if (ret & (1 << RETRO_DEVICE_ID_JOYPAD_L2))
      buttons |= Core::Input::Controllers::VsSystem::COIN_1;

   if (ret & (1 << RETRO_DEVICE_ID_JOYPAD_R2))
      buttons |= Core::Input::Controllers::VsSystem::COIN_2;

   vsSystem.insertCoin = buttons;

   return true;
}

static void map_zapper_position(int x, int y, int border, int min_x, int max_x, int min_y, int max_y)
{
   if (border)
   {
      cur_x = map_widescreen_x(x, min_x, max_x, border);
      cur_y = min_y + (y + 0x7FFF) * (max_y - min_y) / (0x7FFF * 2);
   }
   else
   {
      cur_x = x != 0 ? (x + 0x7FFF) * max_x / (0x7FFF * 2) : crossx;
      cur_y = y != 0 ? (y + 0x7FFF) * max_y / (0x7FFF * 2) : crossy;
   }
}

static bool NST_CALLBACK zapper_callback(Api::Base::UserData data, Core::Input::Controllers::Zapper& zapper)
{
   int min_x = overscan_h_left;
   int max_x = 255 - overscan_h_right;
   int min_y = overscan_v_top;
   int max_y = 239 - overscan_v_bottom;
   const int border = get_border_width();

   zapper.fire = 0;

   if (show_crosshair)
      show_crosshair = SHOW_CROSSHAIR_ON;

   switch (zapper_device)
   {
      case ZAPPER_DEVICE_LIGHTGUN:
         if (!aux_gun_offscreen)
            map_zapper_position(aux_gun_x, aux_gun_y, border, min_x, max_x, min_y, max_y);
         else
         {
            cur_x = border ? -1 : min_x;
            cur_y = min_y;
         }

         if (aux_gun_trigger) {
            zapper.x = cur_x;
            zapper.y = cur_y;
            zapper.fire = 1;
         }

         if (aux_gun_reload) {
            zapper.x = ~1U;
            zapper.fire = 1;
         }
         break;
      case ZAPPER_DEVICE_MOUSE:
      {
         int dx, dy;
         take_mouse_delta(&dx, &dy);
         cur_x += dx;
         cur_y += dy;

         if (cur_x < min_x)
            cur_x = min_x;
         else if (cur_x > max_x)
            cur_x = max_x;

         if (cur_y < min_y)
            cur_y = min_y;
         else if (cur_y > max_y)
            cur_y = max_y;

         if (aux_mouse_left)
         {
            zapper.x = cur_x;
            zapper.y = cur_y;
            zapper.fire = 1;
         }
         break;
      }
      case ZAPPER_DEVICE_POINTER:
         map_zapper_position(aux_pointer_x, aux_pointer_y, border, min_x, max_x, min_y, max_y);

         if (aux_pointer_pressed)
         {
            zapper.x = cur_x;
            zapper.y = cur_y;
            zapper.fire = 1;
         }
         break;
      default:
         break;
   }

   if (show_crosshair == SHOW_CROSSHAIR_ON && border && (cur_x < min_x || cur_x > max_x))
      show_crosshair = SHOW_CROSSHAIR_OFF;

   if (cur_x > max_x) { crossx = max_x; }
   else if (cur_x < min_x) { crossx = min_x; }
   else { crossx = cur_x; }

   if (cur_y > max_y) { crossy = max_y; }
   else if (cur_y < min_y) { crossy = min_y; }
   else { crossy = cur_y; }

   return true;
}

static void poll_fds_buttons()
{
   if (machine->Is(Nes::Api::Machine::DISK))
   {
      bool pressed_l = pad_state[0] & (1 << RETRO_DEVICE_ID_JOYPAD_L);
      bool pressed_r = pad_state[0] & (1 << RETRO_DEVICE_ID_JOYPAD_R);

      bool curL         = pressed_l;

      if (curL && !prevL)
      {
         if (!fds->IsAnyDiskInserted()) {
            fds->InsertDisk(0, 0);
            display_msg(RETRO_LOG_INFO, 2000, "Disk Inserted");
         }
         else if (fds->CanChangeDiskSide()) {
            fds->ChangeSide();
            std::string msg = std::string("Switched to Disk ") +
                (fds->GetCurrentDisk() == 0 ? "1" : "2") +
                " Side " + (fds->GetCurrentDiskSide() == 0 ? "A" : "B");
            display_msg(RETRO_LOG_INFO, 2000, msg.c_str());
         }
      }
      prevL = curL;

      bool curR         = pressed_r;

      if (curR && !prevR && (fds->GetNumDisks() > 1))
      {
         int currdisk = fds->GetCurrentDisk();
         fds->EjectDisk();
         fds->InsertDisk(!currdisk, 0);

         std::string msg = std::string("Disk ") + (fds->GetCurrentDisk() ? "2" : "1");

         if (fds->IsAnyDiskInserted())
            msg += " Inserted";
         else
            msg += " Ejected";

         display_msg(RETRO_LOG_INFO, 2000, msg.c_str());
      }
      prevR = curR;
   }
}

static void reload_image(void);

static void check_variables(void)
{
   static bool last_ntsc_val_same;
   struct retro_variable var = {0};
   struct retro_core_option_display option_display;

   Api::Sound sound(emulator);
   Api::Video video(emulator);
   Api::Video::RenderState renderState;
   Api::Machine machine(emulator);
   Api::Video::RenderState::Filter filter;

   /* System */

   var.key = "nestopia_favored_system"; // Favored System
   favsystem = Api::Machine::FAVORED_NES_NTSC;
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "pal") == 0)
         favsystem = Api::Machine::FAVORED_NES_PAL;
      else if (strcmp(var.value, "famicom") == 0)
         favsystem = Api::Machine::FAVORED_FAMICOM;
      else if (strcmp(var.value, "dendy") == 0)
         favsystem = Api::Machine::FAVORED_DENDY;
   }

   var.key = "nestopia_force_system"; // Force System
   forcesys = 0;
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "ntsc") == 0)
         forcesys = 1;
      else if (strcmp(var.value, "pal") == 0)
         forcesys = 2;
      else if (strcmp(var.value, "famicom") == 0)
         forcesys = 3;
      else if (strcmp(var.value, "dendy") == 0)
         forcesys = 4;
   }

   /* Force System overrides Favored System, which is only a preference */
   if (forcesys)
      favsystem = (Api::Machine::FavoredSystem)(forcesys - 1);

   machine.SetSystemForced(forcesys != 0);

   /* A forced system dictates the region, otherwise the image does */
   Api::Machine::Mode mode = forcesys ?
      ((favsystem & 0x1) ? Api::Machine::PAL : Api::Machine::NTSC) :
      machine.GetDesiredMode();

   /* Switching region on a running machine power cycles it, which drops an
    * FDS game back to the BIOS screen unless its disk goes in again.  The
    * machine is still off the first time through, where the disk has not
    * been inserted yet and retro_load_game() does it instead. */
   bool region_switched = (mode != machine.GetMode()) &&
      machine.Is(Api::Machine::ON);

   machine.SetMode(mode);

   is_pal = (machine.GetMode() == Api::Machine::PAL);
   if (audio) delete audio;
   audio_spf = is_pal ? (SAMPLERATE / 50) : (SAMPLERATE / 60);
   audio = new Api::Sound::Output(audio_buffer, audio_spf);

   var.key = "nestopia_fds_auto_insert"; // FDS Auto Insert
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
      fds_auto_insert = (strcmp(var.value, "enabled") == 0);

   var.key = "nestopia_fds_savefile_format"; // FDS Savefile Format
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "sav_ups") == 0)
         fds_savefile_format = FDS_SAVEFILE_SAV_UPS;
      else if (strcmp(var.value, "ups") == 0)
         fds_savefile_format = FDS_SAVEFILE_UPS;
      else if (strcmp(var.value, "ips") == 0)
         fds_savefile_format = FDS_SAVEFILE_IPS;

      /* FDS savefile format checks are positioned here to allow changes at runtime.
       * This makes it possible to convert any savefile currently in use to the preferred format.*/
      fds_sav_extension = (fds_savefile_format == FDS_SAVEFILE_SAV_UPS);
      fds_ups_extension = (fds_savefile_format == FDS_SAVEFILE_UPS);
      fds_ips_extension = (fds_savefile_format == FDS_SAVEFILE_IPS);
      fds_patch_format_ups = ((fds_savefile_format == FDS_SAVEFILE_SAV_UPS) ||
                              (fds_savefile_format == FDS_SAVEFILE_UPS));
      fds_patch_format_ips = (fds_savefile_format == FDS_SAVEFILE_IPS);
   }

   /* Video */

   var.key = "nestopia_blargg_ntsc_filter"; // Blargg NTSC Filter
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "disabled") == 0)
         blargg_ntsc = 0;
      else if (strcmp(var.value, "composite") == 0)
         blargg_ntsc = 2;
      else if (strcmp(var.value, "svideo") == 0)
         blargg_ntsc = 3;
      else if (strcmp(var.value, "rgb") == 0)
         blargg_ntsc = 4;
      else if (strcmp(var.value, "monochrome") == 0)
         blargg_ntsc = 5;
   }

   /* The NTSC filter reshapes PPU output, of which an NSF has none, and
    * the player screen is laid out in 256x240 pixel coordinates.  Pin
    * the frame to that regardless of the setting. */
   if (is_nsf)
      blargg_ntsc = 0;

   switch(blargg_ntsc)
   {
      case 0: // Disabled
         filter = Api::Video::RenderState::FILTER_NONE;
         video_width = Api::Video::Output::WIDTH;
         video.SetSaturation(Api::Video::DEFAULT_SATURATION);
         break;
      case 2: // Composite Video
         filter = Api::Video::RenderState::FILTER_NTSC;
         video.SetSharpness(Api::Video::DEFAULT_SHARPNESS_COMP);
         video.SetColorResolution(Api::Video::DEFAULT_COLOR_RESOLUTION_COMP);
         video.SetColorBleed(Api::Video::DEFAULT_COLOR_BLEED_COMP);
         video.SetColorArtifacts(Api::Video::DEFAULT_COLOR_ARTIFACTS_COMP);
         video.SetColorFringing(Api::Video::DEFAULT_COLOR_FRINGING_COMP);
         video.SetSaturation(Api::Video::DEFAULT_SATURATION_COMP);
         video_width = Api::Video::Output::NTSC_WIDTH;
         break;
      case 3: // S-Video
         filter = Api::Video::RenderState::FILTER_NTSC;
         video.SetSharpness(Api::Video::DEFAULT_SHARPNESS_SVIDEO);
         video.SetColorResolution(Api::Video::DEFAULT_COLOR_RESOLUTION_SVIDEO);
         video.SetColorBleed(Api::Video::DEFAULT_COLOR_BLEED_SVIDEO);
         video.SetColorArtifacts(Api::Video::DEFAULT_COLOR_ARTIFACTS_SVIDEO);
         video.SetColorFringing(Api::Video::DEFAULT_COLOR_FRINGING_SVIDEO);
         video.SetSaturation(Api::Video::DEFAULT_SATURATION_SVIDEO);
         video_width = Api::Video::Output::NTSC_WIDTH;
         break;
      case 4: // RGB Scart
         filter = Api::Video::RenderState::FILTER_NTSC;
         video.SetSharpness(Api::Video::DEFAULT_SHARPNESS_RGB);
         video.SetColorResolution(Api::Video::DEFAULT_COLOR_RESOLUTION_RGB);
         video.SetColorBleed(Api::Video::DEFAULT_COLOR_BLEED_RGB);
         video.SetColorArtifacts(Api::Video::DEFAULT_COLOR_ARTIFACTS_RGB);
         video.SetColorFringing(Api::Video::DEFAULT_COLOR_FRINGING_RGB);
         video.SetSaturation(Api::Video::DEFAULT_SATURATION_RGB);
         video_width = Api::Video::Output::NTSC_WIDTH;
         break;
     case 5: // Monochrome
         filter = Api::Video::RenderState::FILTER_NTSC;
         video.SetSharpness(Api::Video::DEFAULT_SHARPNESS_MONO);
         video.SetColorResolution(Api::Video::DEFAULT_COLOR_RESOLUTION_MONO);
         video.SetColorBleed(Api::Video::DEFAULT_COLOR_BLEED_MONO);
         video.SetColorArtifacts(Api::Video::DEFAULT_COLOR_ARTIFACTS_MONO);
         video.SetColorFringing(Api::Video::DEFAULT_COLOR_FRINGING_MONO);
         video.SetSaturation(Api::Video::DEFAULT_SATURATION_MONO);
         video_width = Api::Video::Output::NTSC_WIDTH;
         break;
   }

   var.key = "nestopia_palette"; // Palette
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      bool decoder = false;
      if (strcmp(var.value, "consumer") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_YUV);
         video.SetDecoder(Api::Video::DECODER_CONSUMER);
         decoder = true;
      }
      else if (strcmp(var.value, "canonical") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_YUV);
         video.SetDecoder(Api::Video::DECODER_CANONICAL);
         decoder = true;
      }
      else if (strcmp(var.value, "alternative") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_YUV);
         video.SetDecoder(Api::Video::DECODER_ALTERNATIVE);
         decoder = true;
      }
      else if (strcmp(var.value, "cxa2025as") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_YUV);
         video.SetDecoder(Api::Video::DECODER_CXA2025AS_US);
         decoder = true;
      }
      else if (strcmp(var.value, "cxa2025as_jp") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_YUV);
         video.SetDecoder(Api::Video::DECODER_CXA2025AS_JP);
         decoder = true;
      }
      else if (strcmp(var.value, "rgb") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_RGB);
      }
      else if (strcmp(var.value, "royaltea") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(royaltea_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "pal") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(pal_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "digital-prime-fbx") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(digital_prime_fbx_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "magnum-fbx") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(magnum_fbx_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "smoothv2-fbx") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(smoothv2_fbx_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "composite-direct-fbx") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(composite_direct_fbx_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "pvm-style-d93-fbx") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(pvm_style_d93_fbx_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "ntsc-hardware-fbx") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(ntsc_hardware_fbx_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "nes-classic-fbx-fs") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(nes_classic_fbx_fs_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "restored-wii-vc") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(restored_wii_vc_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "wii-vc") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(wii_vc_palette, Api::Video::Palette::STD_PALETTE);
      }
      else if (strcmp(var.value, "raw") == 0) {
         /* outputs raw chroma/level/emphasis in the R/G/B channels
          * that can be decoded by the frontend (using shaders for example)
          * the following formulas can be used to extract the
          * values back from a normalized R/G/B triplet
          * chroma   = floor((R * 15.0) + 0.5)
          * level    = floor((G *  3.0) + 0.5)
          * emphasis = floor((B *  7.0) + 0.5) */
         unsigned char raw_palette[512][3];
         int i;
         for (i = 0; i < 512; i++)
         {
            raw_palette[i][0] = (((i >> 0) & 0xF) * 255) / 15;
            raw_palette[i][1] = (((i >> 4) & 0x3) * 255) / 3;
            raw_palette[i][2] = (((i >> 6) & 0x7) * 255) / 7;
         }
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom(raw_palette, Api::Video::Palette::EXT_PALETTE);
      }
      else if (strcmp(var.value, "custom") == 0) {
         video.GetPalette().SetMode(Api::Video::Palette::MODE_CUSTOM);
         video.GetPalette().SetCustom((const byte(*)[3])custpal, Api::Video::Palette::STD_PALETTE);
      }

      // Fix up palette for VS. System
      Api::Cartridge cart(emulator);
      if (!machine.Is(Api::Machine::DISK) && cart.GetProfile()) {
         switch (cart.GetProfile()->system.type) {
            case Api::Cartridge::Profile::System::VS_UNISYSTEM:
            case Api::Cartridge::Profile::System::VS_DUALSYSTEM: {
               if (!decoder) { // If we're using an internal decoder, no override
                  video.GetPalette().SetMode(Api::Video::Palette::MODE_YUV);
                  video.SetDecoder(Api::Video::DECODER_CONSUMER);
               }
            }
            default: break;
         }
      }
   }

   var.key = "nestopia_overscan_v_top"; // Mask Overscan (Top Vertical)
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
      overscan_v_top = atoi(var.value);

   var.key = "nestopia_overscan_v_bottom"; // Mask Overscan (Bottom Vertical)
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
      overscan_v_bottom = atoi(var.value);

   var.key = "nestopia_overscan_h_left"; // Mask Overscan (Left Horizontal)
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
      overscan_h_left = atoi(var.value);

   var.key = "nestopia_overscan_h_right"; // Mask Overscan (Right Horizontal)
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
      overscan_h_right = atoi(var.value);

   /* Overscan masking hides the glitchy edges of a PPU frame.  There is
    * no PPU frame here, only the player screen, and cropping it by up
    * to 24 lines would eat the transport legend. */
   if (is_nsf)
      overscan_v_top = overscan_v_bottom = overscan_h_left = overscan_h_right = 0;

   var.key = "nestopia_aspect"; // Preferred Aspect Ratio
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
   {
      if (!strcmp(var.value, "ntsc"))
         aspect_ratio_mode = 1;
      else if (!strcmp(var.value, "pal"))
         aspect_ratio_mode = 2;
      else if (!strcmp(var.value, "4:3"))
         aspect_ratio_mode = 3;
      else if (!strcmp(var.value, "uncorrected"))
         aspect_ratio_mode = 4;
      else if (!strcmp(var.value, "5:4"))
         aspect_ratio_mode = 5;
      else
         aspect_ratio_mode = 0;
   }

   var.key = "nestopia_widescreen";
   widescreen_aspect_ratio = 0.0;
   if (!is_nsf && machine.Is(Api::Machine::ON) &&
       environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
   {
      if (!strcmp(var.value, "16:10"))
         widescreen_aspect_ratio = 16.0 / 10.0;
      else if (!strcmp(var.value, "enabled"))
         widescreen_aspect_ratio = 16.0 / 9.0; // Keep existing widescreen settings.
      else if (!strcmp(var.value, "2:1"))
         widescreen_aspect_ratio = 2.0;
      else if (!strcmp(var.value, "21:9"))
         widescreen_aspect_ratio = 21.0 / 9.0;
      else if (!strcmp(var.value, "32:9"))
         widescreen_aspect_ratio = widest_aspect_ratio;
   }

   const unsigned border = get_border_width();
   if (border)
   {
      /* Each column of side pixels uses 32 bits for the two 16-bit strips. */
      const unsigned buffer_width = get_picture_width() + 2 * border + get_side_pixel_width(border);
      if (buffer_width > widescreen_buffer_width)
      {
         const size_t size = buffer_width * Api::Video::Output::HEIGHT * sizeof(uint32_t);
#ifdef _3DS
         uint32_t* buffer = static_cast<uint32_t*>(linearMemAlign(size, 0x80));
#else
         uint32_t* buffer = static_cast<uint32_t*>(malloc(size));
#endif
         if (buffer)
         {
#ifdef _3DS
            if (widescreen_buffer)
               linearFree(widescreen_buffer);
#else
            free(widescreen_buffer);
#endif
            widescreen_buffer = buffer;
            widescreen_buffer_width = buffer_width;
         }
         else
         {
            widescreen_aspect_ratio = 0.0;
            if (log_cb)
               log_cb(RETRO_LOG_WARN, "Could not allocate the widescreen video buffer\n");
         }
      }
   }

   var.key = "nestopia_widescreen_darkening";
   widescreen_border_brightness = 50;
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
   {
      if (!strcmp(var.value, "off"))
         widescreen_border_brightness = 100;
      else if (!strcmp(var.value, "25"))
         widescreen_border_brightness = 75;
      else if (!strcmp(var.value, "75"))
         widescreen_border_brightness = 25;
   }

   /* Audio */

   var.key = "nestopia_audio_filter"; // Audio Output Filter
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetFilter(strcmp(var.value, "enabled") == 0);

   var.key = "nestopia_dmc_pop_reducer"; // DMC Pop Reducer
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetDmcPopReducer(strcmp(var.value, "enabled") == 0);

   var.key = "nestopia_genie_distortion"; // Game Genie Sound Distortion
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "disabled") == 0)
         sound.SetGenie(0);
      else if (strcmp(var.value, "enabled") == 0)
         sound.SetGenie(1);
   }

   /* "Show settings" are not required if categories are supported */
   option_display.visible = !libretro_supports_option_categories;
   option_display.key = "nestopia_show_advanced_av_settings";
   environ_cb(RETRO_ENVIRONMENT_SET_CORE_OPTIONS_DISPLAY, &option_display);

   var.key = "nestopia_show_advanced_av_settings"; // Show Advanced Audio Settings (Reopen Menu)
   var.value = NULL;
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
   {
      bool show_advanced_av_settings_prev = show_advanced_av_settings;

      show_advanced_av_settings = true;
      if (strcmp(var.value, "disabled") == 0)
         show_advanced_av_settings = false;

      if (show_advanced_av_settings != show_advanced_av_settings_prev)
      {
         size_t i;
         char av_keys[11][40] = {
         "nestopia_audio_vol_sq1",
         "nestopia_audio_vol_sq2",
         "nestopia_audio_vol_tri",
         "nestopia_audio_vol_noise",
         "nestopia_audio_vol_dpcm",
         "nestopia_audio_vol_fds",
         "nestopia_audio_vol_mmc5",
         "nestopia_audio_vol_vrc6",
         "nestopia_audio_vol_vrc7",
         "nestopia_audio_vol_n163",
         "nestopia_audio_vol_s5b"
         };

         option_display.visible = show_advanced_av_settings
                                 || libretro_supports_option_categories;

         for (i = 0; i < 11; i++)
         {
         option_display.key = av_keys[i];
         environ_cb(RETRO_ENVIRONMENT_SET_CORE_OPTIONS_DISPLAY, &option_display);
         }
      }
   }

   var.key = "nestopia_audio_vol_sq1"; // Square 1 Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_SQUARE1, atoi(var.value));

   var.key = "nestopia_audio_vol_sq2"; // Square 2 Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_SQUARE2, atoi(var.value));

   var.key = "nestopia_audio_vol_tri"; // Triangle Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_TRIANGLE, atoi(var.value));

   var.key = "nestopia_audio_vol_noise"; // Noise Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_NOISE, atoi(var.value));

   var.key = "nestopia_audio_vol_dpcm"; // DPCM Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_DPCM, atoi(var.value));

   var.key = "nestopia_audio_vol_fds"; // FDS Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_FDS, atoi(var.value));

   var.key = "nestopia_audio_vol_mmc5"; // MMC5 Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_MMC5, atoi(var.value));

   var.key = "nestopia_audio_vol_vrc6"; // VRC6 Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_VRC6, atoi(var.value));

   var.key = "nestopia_audio_vol_vrc7"; // VRC7 Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_VRC7, atoi(var.value));

   var.key = "nestopia_audio_vol_n163"; // N163 Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_N163, atoi(var.value));

   var.key = "nestopia_audio_vol_s5b"; // S5B Channel Volume %
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
      sound.SetVolume(Api::Sound::CHANNEL_S5B, atoi(var.value));

   /* Input */

   var.key = "nestopia_select_adapter"; // 4 Player Adapter
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var) && var.value)
   {
       if (!strcmp(var.value, "auto")) {
           Api::Input(emulator).AutoSelectAdapter();
       }
       else if (!strcmp(var.value, "ntsc")) {
           Api::Input(emulator).ConnectAdapter(Api::Input::ADAPTER_NES);
        }
       else if (!strcmp(var.value, "famicom")) {
           Api::Input(emulator).ConnectAdapter(Api::Input::ADAPTER_FAMICOM);
        }
   }

   var.key = "nestopia_button_shift"; // Shift Buttons Clockwise
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "disabled") == 0)
         bindmap = bindmap_default;
      else if (strcmp(var.value, "enabled") == 0)
         bindmap = bindmap_shifted;
   }

   var.key = "nestopia_arkanoid_device"; // Arkanoid Device
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "mouse") == 0)
         arkanoid_device = ARKANOID_DEVICE_MOUSE;
      if (strcmp(var.value, "pointer") == 0)
         arkanoid_device = ARKANOID_DEVICE_POINTER;
   }

   // https://www.nesdev.org/wiki/Arkanoid_controller
   // There are two different Arkanoid (or Vaus) controllers.
   // And each controller has a slightly different range of values.
   var.key = "nestopia_arkanoid_paddle_range"; // Arkanoid Paddle Range
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      // Default full range that will work for both arkanoidI and arkanoidII
      arkanoid_paddle_min = 32;
      arkanoid_paddle_max = 166;
      if (strcmp(var.value, "arkanoidI") == 0)
      {
         arkanoid_paddle_min = 46;
         arkanoid_paddle_max = 166;
      }
      else if (strcmp(var.value, "arkanoidII") == 0)
      {
         arkanoid_paddle_min = 32;
         arkanoid_paddle_max = 153;
      }
   }

   var.key = "nestopia_zapper_device"; // Zapper Device
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "lightgun") == 0)
         zapper_device = ZAPPER_DEVICE_LIGHTGUN;
      else if (strcmp(var.value, "mouse") == 0)
         zapper_device = ZAPPER_DEVICE_MOUSE;
      else if (strcmp(var.value, "pointer") == 0)
         zapper_device = ZAPPER_DEVICE_POINTER;
   }

   var.key = "nestopia_show_crosshair"; // Show Crosshair
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "disabled") == 0)
         show_crosshair = SHOW_CROSSHAIR_DISABLED;
      else
         show_crosshair = SHOW_CROSSHAIR_OFF;
   }

   var.key = "nestopia_turbo_pulse"; // Turbo Pulse Speed
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
      tpulse = atoi(var.value);

   renderState.filter = filter;
   renderState.width = video_width;
   renderState.height = Api::Video::Output::HEIGHT;
   renderState.bits.count = 32;
   renderState.bits.mask.r = 0x00ff0000;
   renderState.bits.mask.g = 0x0000ff00;
   renderState.bits.mask.b = 0x000000ff;
   if (NES_FAILED(video.SetRenderState( renderState )) && log_cb)
      log_cb(RETRO_LOG_WARN, "Nestopia core rejected render state\n");

   /* Emulation Hacks */

   var.key = "nestopia_nospritelimit"; // Remove Sprite Limit
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "disabled") == 0)
         video.EnableUnlimSprites(false);
      else if (strcmp(var.value, "enabled") == 0)
         video.EnableUnlimSprites(true);
   }

   var.key = "nestopia_ram_power_state"; // RAM Power-on State
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE, &var))
   {
      if (strcmp(var.value, "0x00") == 0)
         machine.SetRamPowerState(0);
      else if (strcmp(var.value, "0xFF") == 0)
         machine.SetRamPowerState(1);
      else if (strcmp(var.value, "random") == 0)
         machine.SetRamPowerState(2);
   }

   /* Last, so that it acts on the FDS Auto Insert setting read above */
   if (region_switched)
      fds_reinsert_disk();
}

void retro_run(void)
{
   /* Use the same geometry for input, rendering and video submission. */
   bool updated = false;
   if (environ_cb(RETRO_ENVIRONMENT_GET_VARIABLE_UPDATE, &updated) && updated)
   {
      check_variables();

      /* The system is only read while the image is being parsed */
      if (machine && (loadedsys != favsystem || loadedforced != (forcesys != 0)))
         reload_image();

      video->pitch = video_width * sizeof(uint32_t);
      retro_system_av_info av_info;
      retro_get_system_av_info(&av_info);
      environ_cb(RETRO_ENVIRONMENT_SET_GEOMETRY, &av_info.geometry);
   }

   /* Reassign the request every frame: length[0] comes back holding
    * what was written, and the core clamps to what it has, so leaving
    * the returned value in place would ratchet the request down and
    * back the APU's ring buffer up until it wrapped. */
   audio->length[0] = audio_spf;

   update_input_snapshot();
   poll_fds_buttons();

   if (is_nsf)
      nsf_poll_transport();

   Core::Machine& nes = emulator;
   const unsigned border = get_border_width();
   nes.ppu.SetSidePixels(border ? get_side_pixels(get_picture_width() + 2 * border) : NULL,
      get_side_pixel_width(border));
   emulator.Execute(video, audio, input);
   nes.ppu.SetSidePixels(NULL, 0);

   /* Samples actually written this frame. */
   unsigned frames = audio->length[0];

   if (is_nsf)
   {
      /* Stopping a tune leaves the APU holding whatever the channels
       * were last set to, so the frame is silenced here rather than
       * with Sound::Mute() - see nsf_event_callback(). */
      if (!Api::Nsf(emulator).IsPlaying())
         memset(audio_buffer, 0, frames * sizeof(int16_t));

      nsf_draw_scope(frames);
   }

   if (show_crosshair == SHOW_CROSSHAIR_ON)
      draw_crosshair(crossx, crossy);

   const unsigned width = get_picture_width();
   const unsigned height = get_frame_height();
   const uint32_t* src = video_buffer + video_width * overscan_v_top +
      mask_to_frame(overscan_h_left);
   if (!border)
      video_cb(src, width, height, video->pitch);
   else
   {
      const Core::Video::Renderer::PaletteEntries& rgb = nes.renderer.GetPalette();
      uint32_t palette[Core::Video::Screen::PALETTE];
      for (unsigned i = 0; i < Core::Video::Screen::PALETTE; ++i)
         palette[i] = ((rgb[i][0] * widescreen_border_brightness / 100) << 16) |
                      ((rgb[i][1] * widescreen_border_brightness / 100) << 8) |
                       (rgb[i][2] * widescreen_border_brightness / 100);

      const unsigned side_width = get_side_pixel_width(border);
      const unsigned output_width = width + 2 * border;
      const Core::Video::Screen::Pixel* sides = get_side_pixels(output_width) + 2 * overscan_v_top * side_width;
      uint32_t* dst = widescreen_buffer;
      for (unsigned y = 0; y < height; y++, dst += output_width, sides += 2 * side_width)
      {
         memcpy(dst + border, src + y * video_width, width * sizeof(uint32_t));
         for (unsigned x = 0; x < border; ++x)
         {
            const unsigned offset = blargg_ntsc ? x * 3 / 7 : x;
            dst[border - 1 - x] = palette[sides[side_width - 1 - offset]];
            dst[border + width + x] = palette[sides[side_width + offset]];
         }
      }

      video_cb(widescreen_buffer, output_width, height, output_width * sizeof(uint32_t));
   }

   for (unsigned i = 0; i < frames; i++)
      audio_stereo_buffer[i << 1] = audio_stereo_buffer[(i << 1) + 1] = audio_buffer[i];
   audio_batch_cb(audio_stereo_buffer, frames);
}

static void extract_basename(char *buf, const char *path, size_t size)
{
   const char *base = strrchr(path, '/');
   if (!base)
      base = strrchr(path, '\\');
   if (!base)
      base = path;

   if (*base == '\\' || *base == '/')
      base++;

   strncpy(buf, base, size - 1);
   buf[size - 1] = '\0';

   char *ext = strrchr(buf, '.');
   if (ext)
      *ext = '\0';
}

static void extract_directory(char *buf, const char *path, size_t size)
{
   strncpy(buf, path, size - 1);
   buf[size - 1] = '\0';

   char *base = strrchr(buf, '/');
   if (!base)
      base = strrchr(buf, '\\');

   if (base)
      *base = '\0';
   else
      buf[0] = '\0';
}


/* Smallest power of two that covers n, and the largest that fits under it. */
static size_t memdesc_pow2_ceil(size_t n)
{
   size_t win = 1;

   while (win < n)
      win <<= 1;

   return win;
}

static size_t memdesc_pow2_floor(size_t n)
{
   size_t win = 1;

   while ((win << 1) <= n)
      win <<= 1;

   return win;
}

/* Largest aligned power-of-two block that fits at start.  CPU-space blocks are
 * published in these so each one can carry a zero select and let the frontend
 * derive it, which it only does for an aligned power-of-two length. */
static size_t memdesc_chunk(size_t start, size_t len)
{
   size_t win = memdesc_pow2_floor(len);

   while (win > 1 && (start & (win - 1)))
      win >>= 1;

   return win;
}

/* Bits a PPU-space address has to share with start.  Every bit set in start
 * must also be set here, or the frontend rejects the descriptor and abandons
 * the rest of the map; fceumm passes a bare PPU_BIT and trips exactly that. */
static size_t memdesc_ppu_select(size_t start, size_t len)
{
   return PPU_BIT | (start & 0xFFFFU) | (0xFFFFU & ~(memdesc_pow2_ceil(len) - 1));
}

static void memdesc_emit(unsigned *n, void *ptr, size_t start, size_t len,
      uint64_t flags, size_t select, const char *addrspace)
{
   if (*n >= MAX_MEMORY_DESCRIPTORS || !ptr || !len)
      return;

   memory_descriptors[*n].flags      = flags;
   memory_descriptors[*n].ptr        = ptr;
   memory_descriptors[*n].offset     = 0;
   memory_descriptors[*n].start      = start;
   memory_descriptors[*n].select     = select;
   memory_descriptors[*n].disconnect = 0;
   memory_descriptors[*n].len        = len;
   memory_descriptors[*n].addrspace  = addrspace;

   if (log_cb)
      log_cb(RETRO_LOG_INFO, "[Nestopia]: memory map: %-6s $%08X %5u bytes%s\n",
            addrspace ? addrspace : "CPU", (unsigned)start, (unsigned)len,
            (flags & RETRO_MEMDESC_CONST) ? " ro" : "");

   ++(*n);
}

static const char *memdesc_ppu_name(Nes::Api::Memory::Type type)
{
   switch (type)
   {
      case Nes::Api::Memory::TYPE_NAMETABLE_RAM: return "PPUNTA";
      case Nes::Api::Memory::TYPE_PALETTE_RAM:   return "PPUPAL";
      case Nes::Api::Memory::TYPE_OAM:           return "PPUOAM";
      default:                                   return "PPUCHR";
   }
}

static void set_memory_map(void)
{
   Nes::Api::Memory imemory(emulator);
   unsigned long count = imemory.NumRegions();
   unsigned n = 0;
   unsigned long i;

   memset(memory_descriptors, 0, sizeof(memory_descriptors));

   for (i = 0; i < count; i++)
   {
      Nes::Api::Memory::Region r = imemory.GetRegion(i);
      uint64_t flags = r.writable ? 0 : RETRO_MEMDESC_CONST;
      size_t start;
      size_t len;

      if (!r.data || !r.size)
         continue;

      /* PPU-side memory is lifted above the 6502's 64k.  Descriptor lookup in
       * both RetroArch and rcheevos matches on start and select and ignores
       * the address space name, so without the bit a cartridge address could
       * resolve into nametable or palette RAM. */
      if (r.space != Nes::Api::Memory::SPACE_CPU)
      {
         start = PPU_BIT | (r.type == Nes::Api::Memory::TYPE_OAM
                              ? (size_t)OAM_BASE : (size_t)r.address);

         memdesc_emit(&n, r.data, start, r.size, flags,
               memdesc_ppu_select(start, r.size), memdesc_ppu_name(r.type));
         continue;
      }

      /* Trim to what is reachable at the base address: MMC5 can carry 64k of
       * work RAM but only banks 8k into $6000-$7FFF at a time, and a
       * descriptor cannot express the banking. */
      start = r.address;
      len   = r.size;

      if (start < 0x8000U && start + len > 0x8000U)
         len = 0x8000U - start;
      if (start + len > 0x10000U)
         len = 0x10000U - start;

      if (r.type == Nes::Api::Memory::TYPE_SYSTEM_RAM)
      {
         /* 2k mirrored four times across $0000-$1FFF.  Published as four
          * plain descriptors rather than one block with a disconnect mask,
          * so there is no bit juggling for the frontend to reinterpret. */
         size_t m;

         for (m = 0; m < 0x2000U; m += len)
            memdesc_emit(&n, r.data, m, len,
                  flags | RETRO_MEMDESC_SYSTEM_RAM, 0, NULL);
         continue;
      }

      /* SAVE_RAM means battery backed or flash, and the frontend may persist
       * anything carrying it.  Most MMC3 carts have work RAM that dies with
       * the power, so only battery-backed blocks are flagged; the rest are
       * still mapped, just not advertised as savable. */
      if (r.type == Nes::Api::Memory::TYPE_WORK_RAM && r.battery)
         flags |= RETRO_MEMDESC_SAVE_RAM;

      while (len)
      {
         size_t chunk = memdesc_chunk(start, len);

         memdesc_emit(&n, (unsigned char*)r.data + (start - r.address),
               start, chunk, flags, 0, NULL);

         start += chunk;
         len   -= chunk;
      }
   }

   memory_map.descriptors     = memory_descriptors;
   memory_map.num_descriptors = n;

   if (n)
      environ_cb(RETRO_ENVIRONMENT_SET_MEMORY_MAPS, &memory_map);
}

/* Rebuild the image with the system check_variables() just settled on.
 * Save RAM lives inside the board, so it is carried across by hand: the
 * frontend's copy is only written back when content is first loaded. */
static void reload_image(void)
{
   std::string sav;
   std::stringstream ss(rom_buf);

   if (sram && sram_size)
      sav.assign(reinterpret_cast<const char*>(sram), sram_size);

   machine->Power(false);
   machine->Unload();

   if (machine->Load(ss, favsystem))
      return;

   loadedsys = favsystem;
   loadedforced = (forcesys != 0);

   if (!sav.empty() && sram && sram_size == sav.size())
      memcpy(sram, sav.data(), sram_size);

   machine->Power(true);
   set_memory_map();
   check_variables();

   /* A freshly loaded image comes up with an empty drive */
   fds_reinsert_disk();
}

bool retro_load_game(const struct retro_game_info *info)
{
   const char *dir;
   char nestopia_dir[PATH_MAX_LENGTH];
   char db_path[PATH_MAX_LENGTH];
   char palette_path[PATH_MAX_LENGTH];

   struct retro_input_descriptor desc[] = {
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_LEFT,  "D-Pad Left" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_UP,    "D-Pad Up" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_DOWN,  "D-Pad Down" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_RIGHT, "D-Pad Right" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_B,     "B" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_A,     "A" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_X,     "Turbo A" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_Y,     "Turbo B" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_L,     "(FDS) Disk Side Change" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_R,     "(FDS) Eject Disk" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_L2,    "(VSSystem) Coin 1" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_R2,    "(VSSystem) Coin 2" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_L3,    "(Famicom) Microphone" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_SELECT,   "Select" },
      { 0, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_START,    "Start" },

      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_LEFT,  "D-Pad Left" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_UP,    "D-Pad Up" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_DOWN,  "D-Pad Down" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_RIGHT, "D-Pad Right" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_B,     "B" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_A,     "A" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_X,     "Turbo A" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_Y,     "Turbo B" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_L,     "(FDS) Disk Side Change" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_R,     "(FDS) Eject Disk" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_SELECT,   "Select" },
      { 1, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_START,    "Start" },

      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_LEFT,  "D-Pad Left" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_UP,    "D-Pad Up" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_DOWN,  "D-Pad Down" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_RIGHT, "D-Pad Right" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_B,     "B" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_A,     "A" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_X,     "Turbo A" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_Y,     "Turbo B" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_L,     "(FDS) Disk Side Change" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_R,     "(FDS) Eject Disk" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_SELECT,   "Select" },
      { 2, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_START,    "Start" },

      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_LEFT,  "D-Pad Left" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_UP,    "D-Pad Up" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_DOWN,  "D-Pad Down" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_RIGHT, "D-Pad Right" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_B,     "B" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_A,     "A" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_X,     "Turbo A" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_Y,     "Turbo B" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_L,     "(FDS) Disk Side Change" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_R,     "(FDS) Eject Disk" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_SELECT,   "Select" },
      { 3, RETRO_DEVICE_JOYPAD, 0, RETRO_DEVICE_ID_JOYPAD_START,    "Start" },

      { 0 },
   };

   const size_t video_size = Api::Video::Output::NTSC_WIDTH * Api::Video::Output::HEIGHT * sizeof(uint32_t);
#ifdef _3DS
   video_buffer = static_cast<uint32_t*>(linearMemAlign(video_size, 0x80));
#else
   video_buffer = static_cast<uint32_t*>(malloc(video_size));
#endif
   if (!video_buffer)
      return false;

   machine = new Api::Machine(emulator);
   input = new Api::Input::Controllers;
   Api::User::fileIoCallback.Set(file_io_callback, 0);

   environ_cb(RETRO_ENVIRONMENT_SET_INPUT_DESCRIPTORS, desc);

   if (!environ_cb(RETRO_ENVIRONMENT_GET_SYSTEM_DIRECTORY, &dir) || !dir)
      return false;

   fill_pathname_join(nestopia_dir, dir, "nestopia", sizeof(nestopia_dir));
   fill_pathname_join(samp_dir, nestopia_dir, "samples", sizeof(samp_dir));

   fill_pathname_join(palette_path, dir, "custom.pal", sizeof(palette_path));

   if (log_cb)
      log_cb(RETRO_LOG_INFO, "Custom palette path: %s\n", palette_path);

   RFILE *custompalette = filestream_open(palette_path,
         RETRO_VFS_FILE_ACCESS_READ, RETRO_VFS_FILE_ACCESS_HINT_NONE);

   if (custompalette)
   {
      filestream_read(custompalette, custpal, sizeof(custpal));
      filestream_close(custompalette);
      if (log_cb)
         log_cb(RETRO_LOG_INFO, "custom.pal loaded from system directory.\n");
   }
   else
   {
      memcpy(custpal, royaltea_palette, sizeof(custpal));
      if (log_cb)
         log_cb(RETRO_LOG_INFO, "custom.pal not found in system directory.\n");
   }

   fill_pathname_join(db_path, dir, "NstDatabase.xml", sizeof(db_path));

   if (log_cb)
      log_cb(RETRO_LOG_INFO, "NstDatabase.xml path: %s\n", db_path);

   Api::Cartridge::Database database(emulator);

   char *db_data       = NULL;
   int64_t db_file_len = 0;

   if (filestream_read_file(db_path, (void**)&db_data, &db_file_len))
   {
      std::istringstream db_external(
            std::string(db_data, (size_t)db_file_len),
            std::istringstream::in | std::istringstream::binary);
      database.Load(db_external);
      free(db_data);
      if (log_cb)
         log_cb(RETRO_LOG_INFO, "Using external XML database\n");
   }
   else
   {
      size_t db_size = sizeof(nst_db_xml)/sizeof(unsigned char);
      std::string db_buf((const char*)nst_db_xml, db_size);
      std::istringstream db_baked(db_buf);
      database.Load(db_baked);
      if (log_cb)
         log_cb(RETRO_LOG_INFO, "Using baked in XML database\n");
   }

   database.Enable(true);
   if (info->path != NULL)
   {
      extract_basename(g_basename, info->path, sizeof(g_basename));
      extract_directory(g_rom_dir, info->path, sizeof(g_rom_dir));
   }

   enum retro_pixel_format fmt = RETRO_PIXEL_FORMAT_XRGB8888;
   if (!environ_cb(RETRO_ENVIRONMENT_SET_PIXEL_FORMAT, &fmt))
   {
      if (log_cb)
         log_cb(RETRO_LOG_ERROR, "XRGB8888 is not supported.\n");
      return false;
   }

   rom_buf.assign(reinterpret_cast<const char*>(info->data), info->size);
   std::stringstream ss(rom_buf);

   if (info->path && (strstr(info->path, ".fds") || strstr(info->path, ".FDS")))
   {
      fds = new Api::Fds(emulator);

      if (fds)
      {
         char fds_bios_path[PATH_MAX_LENGTH];
         char *bios_data     = NULL;
         int64_t bios_size   = 0;

         /* search for BIOS in system directory */
         fill_pathname_join(fds_bios_path, dir, "disksys.rom", sizeof(fds_bios_path));
         if (log_cb)
            log_cb(RETRO_LOG_INFO, "FDS BIOS path: %s\n", fds_bios_path);

         if (!filestream_read_file(fds_bios_path, (void**)&bios_data, &bios_size))
            return false;

         {
            std::istringstream fds_bios_stream(
                  std::string(bios_data, (size_t)bios_size),
                  std::istringstream::in | std::istringstream::binary);
            fds->SetBIOS(&fds_bios_stream);
         }
         free(bios_data);
      }
      else
         return false;
   }

   if (!environ_cb(RETRO_ENVIRONMENT_GET_SAVE_DIRECTORY, &g_save_dir))
   {
      if (log_cb)
         log_cb(RETRO_LOG_ERROR, "Could not find save directory.\n");
   }

   is_pal = false;
   is_nsf = false;
   check_variables();

   if (machine->Load(ss, favsystem))
      return false;

   loadedsys = favsystem;
   loadedforced = (forcesys != 0);

   /* Has to be known before the second check_variables() below, which
    * is what pins the frame geometry for the player screen. */
   is_nsf = machine->Is(Api::Machine::SOUND);
   nsf_prev_buttons = 0;

   Api::Video ivideo(emulator);
   ivideo.SetSharpness(Api::Video::DEFAULT_SHARPNESS_RGB);
   ivideo.SetColorResolution(Api::Video::DEFAULT_COLOR_RESOLUTION_RGB);
   ivideo.SetColorBleed(Api::Video::DEFAULT_COLOR_BLEED_RGB);
   ivideo.SetColorArtifacts(Api::Video::DEFAULT_COLOR_ARTIFACTS_RGB);
   ivideo.SetColorFringing(Api::Video::DEFAULT_COLOR_FRINGING_RGB);

   Api::Video::RenderState state;
   state.filter = Api::Video::RenderState::FILTER_NONE;
   state.width = 256;
   state.height = 240;
   state.bits.count = 32;
   state.bits.mask.r = 0x00ff0000;
   state.bits.mask.g = 0x0000ff00;
   state.bits.mask.b = 0x000000ff;
   ivideo.SetRenderState(state);

   Api::Sound isound(emulator);
   isound.SetSampleRate(SAMPLERATE);

   Api::Input(emulator).AutoSelectControllers();
   Api::Input::Controllers::Pad::callback.Set(&gamepad_callback, NULL);
   Api::Input::Controllers::Paddle::callback.Set(&arkanoid_callback, NULL);
   Api::Input::Controllers::VsSystem::callback.Set(&vssystem_callback, NULL);
   Api::Input::Controllers::Zapper::callback.Set(&zapper_callback, NULL);

   Api::User::eventCallback.Set(nst_cb_event, 0);

   machine->Power(true);

   set_memory_map();

   check_variables();

   if (fds_auto_insert && machine->Is(Nes::Api::Machine::DISK))
      fds->InsertDisk(0, 0);

   if (is_nsf)
   {
      /* Hooked up only now that check_variables() has settled the frame
       * geometry, so the callback never paints at the wrong stride. */
      Api::Nsf::eventCallback.Set(nsf_event_callback, 0);
      Api::Nsf(emulator).StopSong();
      nsf_draw_screen();
   }

   video = new Api::Video::Output(video_buffer, video_width * sizeof(uint32_t));

   if (log_cb)
      log_cb(RETRO_LOG_INFO, "[Nestopia]: Machine is %s.\n", is_pal ? "PAL" : "NTSC");

   return true;
}

void retro_unload_game(void)
{
   Api::Input::Controllers::Pad::callback.Unset();
   Api::Input::Controllers::Paddle::callback.Unset();
   Api::Input::Controllers::VsSystem::callback.Unset();
   Api::Input::Controllers::Zapper::callback.Unset();
   Api::Nsf::eventCallback.Unset();

   if (machine)
   {
      machine->Unload();

      if (machine->Is(Nes::Api::Machine::DISK))
      {
         if (fds)
            delete fds;
         fds = 0;
      }

      delete machine;
   }

   if (video)
      delete video;
   if (audio)
      delete audio;
   if (input)
      delete input;

   machine = 0;
   video   = 0;
   audio   = 0;
   input   = 0;

   sram = 0;
   sram_size = 0;
   state_size = 0;
   rom_buf.clear();
   loadedsys = Api::Machine::FAVORED_NES_NTSC;
   loadedforced = false;

   memset(memory_descriptors, 0, sizeof(memory_descriptors));
   memory_map.descriptors     = NULL;
   memory_map.num_descriptors = 0;
   is_nsf = false;
   nsf_prev_buttons = 0;

#ifdef _3DS
   if (video_buffer)
      linearFree(video_buffer);
   if (widescreen_buffer)
      linearFree(widescreen_buffer);
#else
   free(video_buffer);
   free(widescreen_buffer);
#endif
   video_buffer = NULL;
   widescreen_buffer = NULL;
   widescreen_buffer_width = 0;
   widescreen_aspect_ratio = 0.0;
}

unsigned retro_get_region(void)
{
   return is_pal ? RETRO_REGION_PAL : RETRO_REGION_NTSC;
}

bool retro_load_game_special(unsigned, const struct retro_game_info *, size_t)
{
   return false;
}

size_t retro_serialize_size(void)
{
   if (!state_size) {
      std::stringstream ss;
      if (machine->SaveState(ss, Api::Machine::NO_COMPRESSION))
         return 0;
      state_size = ss.str().size() + tracked_input_state_size_bytes;
   }

   return state_size;
}

bool retro_serialize(void *data, size_t size)
{
   std::stringstream ss;
   if (machine->SaveState(ss, Api::Machine::NO_COMPRESSION))
      return false;

   std::string state = ss.str();
   if (state.size() + tracked_input_state_size_bytes > size)
      return false;

   std::copy(state.begin(), state.end(), reinterpret_cast<char*>(data));

   /* The footer follows the stream. Its last four bytes are reserved, and
      the stream shrinks once the power-on window closes, so everything
      after the tracked input is zeroed rather than left as it was.
   */
   unsigned char *footer = reinterpret_cast<unsigned char*>(data) + state.size();
   memcpy(footer, tstate, 4);
   footer[4] = (unsigned char)cur_x;
   footer[5] = (unsigned char)cur_y;
   footer[6] = prevL;
   footer[7] = prevR;
   memset(footer + 8, 0, size - state.size() - 8);

   return true;
}

bool retro_unserialize(const void *data, size_t size)
{
   const unsigned char *bytes = reinterpret_cast<const unsigned char*>(data);

   if (size < 8 || memcmp(bytes, "NST\x1A", 4))
      return false;

   /* The footer is found from the stream's own length, not the end of the
      buffer, which may be padded. States from before 2024 have none.
   */
   size_t len = bytes[4] | bytes[5] << 8 | bytes[6] << 16 | (size_t)bytes[7] << 24;

   if (len > size - 8)
      return false;

   len += 8;

   std::stringstream ss(std::string(reinterpret_cast<const char*>(data), len));

   if (machine->LoadState(ss))
      return false;

   if (size - len >= 8)
   {
      const unsigned char *footer = bytes + len;
      memcpy(tstate, footer, 4);
      cur_x = footer[4];
      cur_y = footer[5];
      prevL = footer[6];
      prevR = footer[7];
   }

   return true;
}

void *retro_get_memory_data(unsigned id)
{
   Core::Machine& machineGet = emulator;
   switch(id)
   {
      case RETRO_MEMORY_SAVE_RAM:
      return sram;

      case RETRO_MEMORY_SYSTEM_RAM:
      return (void*)&machineGet.cpu.GetRam()[0];

   }

   return NULL;
}

size_t retro_get_memory_size(unsigned id)
{
   Core::Machine& machineGet = emulator;
   switch(id)
   {
      case RETRO_MEMORY_SAVE_RAM:
         return sram_size;

      case RETRO_MEMORY_SYSTEM_RAM:
         return machineGet.cpu.RAM_SIZE;
   }

   return 0;
}

void retro_cheat_reset(void)
{
   Nes::Api::Cheats cheater(emulator);
   cheater.ClearCodes();
}

void retro_cheat_set(unsigned index, bool enabled, const char *code)
{
   Nes::Api::Cheats cheater(emulator);
   Nes::Api::Cheats::Code ggCode;
   char codeCopy[256];
   char *part;

   if (code == NULL) return;
   strcpy(codeCopy,code);
   part = strtok(codeCopy,"+,;._ ");

   while (part)
   {
      if ((strlen(part) == 7) && (part[4]==':'))
      {
         part[4]='\0';
         ggCode.address=strtoul(part,NULL,16);
         ggCode.value=strtoul(part+5,NULL,16);
         cheater.SetCode(ggCode);
      }
      else if ((strlen(part)==10) && (part[4]=='?') && (part[7]==':'))
      {
         part[4]='\0';
         part[7]='\0';
         ggCode.address=strtoul(part,NULL,16);
         ggCode.compare=strtoul(part+5,NULL,16);
         ggCode.useCompare=true;
         ggCode.value=strtoul(part+8,NULL,16);
         cheater.SetCode(ggCode);
      }
      else if (Nes::Api::Cheats::GameGenieDecode(part, ggCode) == RESULT_OK)
         cheater.SetCode(ggCode);
      else if (Nes::Api::Cheats::ProActionRockyDecode(part, ggCode) == RESULT_OK)
         cheater.SetCode(ggCode);
      part = strtok(NULL,"+,;._ ");
   }
}
