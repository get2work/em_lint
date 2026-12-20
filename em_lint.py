#!/usr/bin/env python3
"""A conservative, standalone static linter for Enma source files.

The module is intentionally self-contained and uses only the Python standard
library.  It can lint one source string, one flattened file, or a portable local
include tree without contacting a compiler, host process, or network service.
"""
import argparse
import bisect
import json
import os
import re
import sys
import time
from collections import deque
from dataclasses import dataclass
from pathlib import Path


# ---- lexical core ---------------------------------------------------------

PRAGMA_ONCE = re.compile(r"^\s*#\s*pragma\s+once\b")

RAW_PREFIXES = ("R", "LR", "uR", "UR", "u8R")

class StripError(ValueError):
    """Text the lexer will not guess about: an unterminated literal or comment, a continued // comment."""

def _raw_prefix(text, i):
    j = i
    while j > 0 and (text[j - 1].isalnum() or text[j - 1] == "_"):
        j -= 1
    return text[j:i] in RAW_PREFIXES

def _digit_sep(text, i):
    """A ' between digits of a number (1'000, 0xFF'FF), not a char literal."""
    if i == 0 or i + 1 >= len(text) or not text[i - 1].isalnum() or not text[i + 1].isalnum():
        return False
    j = i
    while j > 0 and (text[j - 1].isalnum() or text[j - 1] in "'_."):
        j -= 1
    return text[j].isdigit()

def _line(text, i):
    return text.count("\n", 0, i) + 1

def lex(text):
    """Yield (kind, start, end) over all of text: kind is "code", "literal" or "comment"."""
    i, n, code = 0, len(text), 0
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if c == '"' and _raw_prefix(text, i):
            open_paren = text.find("(", i + 1)
            delim = text[i + 1:open_paren] if open_paren != -1 else ""
            if open_paren == -1 or len(delim) > 16 or any(ch in delim for ch in ' ()\\\t\n"'):
                raise StripError(f"line {_line(text, i)}: malformed raw string literal")
            end = text.find(")" + delim + '"', open_paren + 1)
            if end == -1:
                raise StripError(f"line {_line(text, i)}: unterminated raw string literal")
            kind, stop = "literal", end + len(delim) + 2
        elif c == '"' or (c == "'" and not _digit_sep(text, i)):
            j = i + 1
            while j < n and text[j] != c:
                if text[j] == "\n":
                    break
                j += 2 if text[j] == "\\" else 1
            if j >= n or text[j] != c:
                what = "string" if c == '"' else "char"
                raise StripError(f"line {_line(text, i)}: unterminated {what} literal")
            kind, stop = "literal", j + 1
        elif c == "/" and nxt == "/":
            stop = text.find("\n", i)
            stop = n if stop == -1 else stop
            if text[i:stop].rstrip(" \t\r").endswith("\\"):
                raise StripError(f"line {_line(text, i)}: // comment ends in a backslash (continues onto the next line)")
            kind = "comment"
        elif c == "/" and nxt == "*":
            end = text.find("*/", i + 2)
            if end == -1:
                raise StripError(f"line {_line(text, i)}: unterminated block comment")
            kind, stop = "comment", end + 2
        else:
            i += 1
            continue
        if code < i:
            yield "code", code, i
        yield kind, i, stop
        i = code = stop
    if code < n:
        yield "code", code, n

def strip_comments(text):
    out = []
    for kind, a, b in lex(text):
        if kind != "comment":
            out.append(text[a:b])
            continue
        if out and out[-1][-1:] in (" ", "\t"):
            out[-1] = out[-1].rstrip(" \t")       # the gap that sat before the comment
            if not out[-1]:
                out.pop()
        newlines = text.count("\n", a, b) if text.startswith("/*", a) else 0
        if newlines:
            out.append("\n" * newlines)
        elif text.startswith("/*", a) and out and out[-1][-1:] != "\n" and text[b:b + 1] not in ("", "\n", " ", "\t"):
            out.append(" ")                       # a block comment separates tokens, like the compiler sees it
    return "".join(out)

# ---- embedded host-name inventory -----------------------------------------

HOST_NAMES = frozenset((
    'above_normal',
    'alt_down',
    'ampm',
    'any_key_down',
    'below_normal',
    'bind',
    'bind_constant_buffers',
    'bind_depth_texture',
    'bind_samplers',
    'bind_structured_buffer',
    'bind_texture_uav',
    'bind_textures',
    'bind_vertex_buffers',
    'buffer_cpu_ptr',
    'buffer_cpu_size',
    'capture_backbuffer',
    'capture_backbuffer_to_file',
    'capture_render_target_to_file',
    'capture_state',
    'capture_window',
    'capture_window_to_file',
    'class_name',
    'clear_depth_stencil',
    'clear_render_target',
    'clear_shader_includes',
    'clear_structured_buffer',
    'clear_texture_rw',
    'clip_pop',
    'clip_push',
    'color',
    'color_from_rgba32',
    'contains_key',
    'copy_buffer',
    'copy_from_clipboard',
    'copy_texture',
    'copy_to_clipboard',
    'cpu_brand',
    'cpu_vendor',
    'create_bitmap',
    'create_blend_state',
    'create_blend_state_per_target',
    'create_compute_shader',
    'create_constant_buffer',
    'create_depth_buffer',
    'create_depth_buffer_ex',
    'create_depth_buffer_msaa',
    'create_depth_stencil_state',
    'create_font',
    'create_font_mem',
    'create_gpu_timer',
    'create_index_buffer',
    'create_mesh_raw',
    'create_pipeline_state',
    'create_rasterizer_state',
    'create_render_target',
    'create_render_target_ex',
    'create_render_target_msaa',
    'create_sampler',
    'create_shader',
    'create_shader_ex',
    'create_shader_from_bytecode',
    'create_structured_buffer',
    'create_texture',
    'create_texture_array',
    'create_texture_ex',
    'create_texture_mipped',
    'create_texture_rw',
    'create_vertex_buffer',
    'ctrl_down',
    'custom_bind_constant_buffer',
    'custom_bind_rt_as_texture',
    'custom_bind_texture',
    'custom_clear_depth_buffer',
    'custom_clear_render_target',
    'custom_draw',
    'custom_draw_buffer',
    'custom_draw_buffer_indexed',
    'custom_draw_buffer_indexed_instanced',
    'custom_draw_buffer_instanced',
    'custom_draw_indexed',
    'custom_reset_render_target',
    'custom_reset_viewport',
    'custom_restore_state',
    'custom_set_depth_stencil_state',
    'custom_set_rasterizer_state',
    'custom_set_render_target',
    'custom_set_render_target_ext',
    'custom_set_scissor',
    'custom_set_viewport',
    'custom_set_viewport_depth',
    'custom_update_texture',
    'day',
    'day_name',
    'destroy_blend_state',
    'destroy_compute_shader',
    'destroy_constant_buffer',
    'destroy_depth_buffer',
    'destroy_depth_stencil_state',
    'destroy_gpu_timer',
    'destroy_index_buffer',
    'destroy_mesh',
    'destroy_pipeline_state',
    'destroy_rasterizer_state',
    'destroy_render_target',
    'destroy_sampler',
    'destroy_shader',
    'destroy_structured_buffer',
    'destroy_texture',
    'destroy_vertex_buffer',
    'dispatch_compute',
    'draw_arc',
    'draw_bitmap',
    'draw_circle',
    'draw_circles',
    'draw_four_corner_gradient',
    'draw_gradient_line',
    'draw_gradient_rect',
    'draw_line',
    'draw_lines',
    'draw_mesh',
    'draw_polygon',
    'draw_procedural',
    'draw_rect',
    'draw_rect_corners',
    'draw_rect_filled',
    'draw_rect_filled_corners',
    'draw_rect_outline_lines',
    'draw_rects',
    'draw_rects_filled',
    'draw_sprite',
    'draw_text',
    'draw_texture',
    'draw_triangle',
    'find_window',
    'generate_texture_mips',
    'get_all_hwnds',
    'get_char_advance',
    'get_font18',
    'get_font20',
    'get_font24',
    'get_font28',
    'get_fps',
    'get_frame_index',
    'get_gpu_frame_ms',
    'get_gpu_name',
    'get_gpu_timer_ms',
    'get_key_name',
    'get_key_state',
    'get_keys_down',
    'get_last_render_error',
    'get_last_shader_error',
    'get_max_text_length',
    'get_mesh_bounds_center',
    'get_mesh_bounds_max',
    'get_mesh_bounds_max_x',
    'get_mesh_bounds_max_y',
    'get_mesh_bounds_max_z',
    'get_mesh_bounds_min',
    'get_mesh_bounds_min_x',
    'get_mesh_bounds_min_y',
    'get_mesh_bounds_min_z',
    'get_mesh_bounds_size',
    'get_mesh_index_count',
    'get_mesh_stride',
    'get_mesh_vert_count',
    'get_mouse_delta',
    'get_mouse_delta_desktop',
    'get_mouse_pos',
    'get_mouse_pos_desktop',
    'get_recent_key_input',
    'get_render_thread_frame_ms',
    'get_scroll_delta',
    'get_text_height',
    'get_text_size',
    'get_text_width',
    'get_texture_height',
    'get_texture_size',
    'get_texture_width',
    'get_tickcount64',
    'get_username',
    'get_view_height',
    'get_view_scale',
    'get_view_size',
    'get_view_width',
    'get_window_class',
    'get_window_height',
    'get_window_pos',
    'get_window_process_id',
    'get_window_size',
    'get_window_thread_id',
    'get_window_title',
    'get_window_width',
    'gpu_timer_begin',
    'gpu_timer_end',
    'highest',
    'hour',
    'hour12',
    'http_get',
    'http_post',
    'http_response_t',
    'is_foreground_window',
    'is_hovered',
    'is_window_active',
    'kernel',
    'key_combo',
    'key_down',
    'key_fired',
    'key_prev_down',
    'key_raw_down',
    'key_singlepress',
    'key_state_t',
    'key_toggle',
    'keys_down_count',
    'last_sender_addr',
    'load_mesh',
    'load_mesh_mem',
    'load_sound',
    'load_texture',
    'load_texture_ex',
    'load_texture_mem',
    'load_texture_mem_ex',
    'local_now_us',
    'lowest',
    'main',
    'max',
    'min',
    'minute',
    'module_info_t',
    'month',
    'month_name',
    'mouse_left_click',
    'mouse_middle_click',
    'mouse_move',
    'mouse_move_relative',
    'mouse_movement_received',
    'mouse_right_click',
    'mouse_scroll',
    'normal',
    'now_millisecond',
    'now_ms',
    'perf_frequency',
    'perf_time',
    'post_message',
    'print',
    'print_console',
    'println',
    'proc_t',
    'process_name',
    'rdtsc',
    'readback_buffer_async',
    'readback_cancel',
    'readback_get',
    'readback_ready',
    'readback_size',
    'readback_state',
    'ref_process',
    'register_routine',
    'reset_2d_target',
    'resolve_render_target',
    'scrolled_down',
    'scrolled_up',
    'second',
    'send_binary',
    'send_char',
    'send_key',
    'send_mouse_input',
    'send_text',
    'send_to',
    'set_2d_target',
    'set_debug_name',
    'set_foreground_window',
    'set_pipeline_state',
    'set_render_targets',
    'set_shader_include',
    'set_thread_priority',
    'shift_down',
    'sleep_ms',
    'sound_inst_t',
    'sound_t',
    'stop_all_sounds',
    'thread_priority',
    'title',
    'udp_create',
    'udp_t',
    'unload',
    'unregister_routine',
    'update_buffer_range',
    'update_index_buffer',
    'update_structured_buffer',
    'update_texture_layer',
    'update_vertex_buffer',
    'utc_offset_seconds',
    'vad_region_t',
    'vec2',
    'vec3',
    'vec4',
    'vk',
    'win_key_down',
    'win_key_press',
    'win_key_up',
    'window_info_t',
    'ws_connect',
    'ws_message_t',
    'ws_t',
    'wstring_to_str',
    'year',
    'yield_cpu',
    'zydis_builder_build',
    'zydis_mnemonic_from_string',
    'zydis_register_from_string',
))

# ---- Enma API arities ------------------------------------------------------

_ENMA_API_ARITIES = {}


def _enma_api_add(ranges, names):
    """Register whitespace-separated exact names sharing accepted ranges."""
    for name in names.split():
        if name in _ENMA_API_ARITIES:
            raise ValueError("duplicate Enma API arity entry: " + name)
        _ENMA_API_ARITIES[name] = ranges


EXACT_0 = ((0, 0),)
EXACT_1 = ((1, 1),)
EXACT_2 = ((2, 2),)
EXACT_3 = ((3, 3),)

# Core > Output, Tracked heap, Raw memory, Engine builtins.
_enma_api_add(EXACT_0, "heap_count time_ms cpu_features")
_enma_api_add(EXACT_1, "print println malloc strmalloc free set_budget set_memory_budget")
_enma_api_add(EXACT_2, "aligned_alloc realloc assert")
_enma_api_add(EXACT_3, "memcpy memmove memset memcmp")

# Exceptions > termination and exception_ptr free functions.
_enma_api_add(EXACT_0, "std::get_terminate std::terminate std::current_exception")
_enma_api_add(EXACT_1, "std::set_terminate std::rethrow_exception std::make_exception_ptr")

# STD Library > pair, tuple, variant, any, smart pointers, and error codes.
_enma_api_add(EXACT_0, "std::generic_category std::system_category std::declval")
_enma_api_add(EXACT_1, "std::get std::get_if std::holds_alternative std::make_from_tuple "
              "std::make_any std::any_cast std::static_pointer_cast "
              "std::dynamic_pointer_cast std::const_pointer_cast "
              "std::reinterpret_pointer_cast std::get_deleter "
              "std::make_error_code std::make_error_condition")
_enma_api_add(EXACT_2, "std::make_pair std::apply")
_enma_api_add(((0, None),), "std::make_tuple std::tie std::forward_as_tuple "
                        "std::make_unique std::make_shared")
# The reference documents one- and two-variant forms only: visit(f, v) and
# visit(f, v, w).  It does not publish an open runtime-argument pack.
_enma_api_add(((2, 3),), "std::visit")

# STD Library > Memory algorithms.
_enma_api_add(EXACT_1, "std::destroy_at")
_enma_api_add(EXACT_2, "std::destroy std::destroy_n std::uninitialized_default_construct "
              "std::uninitialized_default_construct_n std::uninitialized_value_construct "
              "std::uninitialized_value_construct_n")
_enma_api_add(EXACT_3, "std::uninitialized_copy std::uninitialized_copy_n "
              "std::uninitialized_move std::uninitialized_move_n "
              "std::uninitialized_fill std::uninitialized_fill_n")
_enma_api_add(((1, None),), "std::construct_at")

# STD Library > String algorithms.
_enma_api_add(EXACT_1, "std::to_upper std::to_lower std::reverse std::trim std::trim_left "
              "std::trim_right std::chars")
_enma_api_add(EXACT_2, "std::split std::repeat std::starts_with_i std::ends_with_i")
_enma_api_add(EXACT_3, "std::pad_left std::pad_right")

# STD Library > Numeric limits and character classification (free functions).
_enma_api_add(EXACT_1, "std::isdigit std::isalpha std::isalnum std::isspace std::islower "
              "std::isupper std::isxdigit std::isblank std::iscntrl std::isprint "
              "std::isgraph std::ispunct std::tolower std::toupper")

# STD Library > Conversion and formatting.  Defaults and the two documented
# std::format overloads are represented as accepted call counts.
_enma_api_add(((1, 3),), "std::stoi std::stol std::stoll std::stoul std::stoull")
_enma_api_add(((1, 2),), "std::stof std::stod")
_enma_api_add(EXACT_1, "std::to_string std::to_wstring")
_enma_api_add(EXACT_2, "std::join")
_enma_api_add(EXACT_3, "std::replace_all std::replace_first")
_enma_api_add(((1, None),), "std::format")

# STD Library > Container algorithms and comparison-category predicates.
_enma_api_add(EXACT_1, "std::is_eq std::is_neq std::is_lt std::is_lteq std::is_gt std::is_gteq")
_enma_api_add(((1, 3),), "std::sort std::min std::max std::minmax")
_enma_api_add(((3, 4),), "std::clamp")
_enma_api_add(EXACT_1, "std::sum std::min_of std::max_of std::min_idx std::max_idx "
              "std::size std::begin std::end std::cbegin std::cend std::move "
              "std::forward std::as_const std::addressof std::bit_cast")
_enma_api_add(((1, 2),), "std::next std::prev")
_enma_api_add(EXACT_2, "std::transform std::filter std::any_of std::all_of std::find_if "
              "std::distance std::advance std::swap std::exchange")
_enma_api_add(EXACT_3, "std::reduce std::find std::binary_search std::copy std::fill "
              "std::accumulate std::count_if")

# STD Library > Threads (namespace free functions only).
_enma_api_add(EXACT_0, "std::this_thread::get_id std::this_thread::yield")
_enma_api_add(EXACT_1, "std::this_thread::sleep_for std::this_thread::sleep_until")

# STD Library > Global helpers (explicitly documented at global scope).
_enma_api_add(EXACT_1, "int_to_str float_to_str bool_to_str char_to_str chr ord hex_decode "
              "hex_to_int base64_encode base64_decode url_encode url_decode "
              "wstring_from_str wstring_to_str wstring_from_wchar_ptr "
              "wstring_from_utf8_ptr")
# hex_encode has documented string and integer overloads, both unary.
_enma_api_add(EXACT_1, "hex_encode")

# Math > scalar functions.  The reference explicitly grants the std:: spelling
# only to the listed aliases; Enma-only helpers remain bare.
_enma_api_MATH_STD_1 = (
    "sin cos tan asin acos atan sinh cosh tanh asinh acosh atanh sqrt cbrt "
    "exp log log2 log10 floor ceil round abs fabs"
)
_enma_api_MATH_STD_2 = "atan2 pow hypot fmod copysign nextafter fmin fmax"
_enma_api_add(EXACT_1, _enma_api_MATH_STD_1)
_enma_api_add(EXACT_1, " ".join("std::" + name for name in _enma_api_MATH_STD_1.split()))
_enma_api_add(EXACT_2, _enma_api_MATH_STD_2)
_enma_api_add(EXACT_2, " ".join("std::" + name for name in _enma_api_MATH_STD_2.split()))
_enma_api_add(EXACT_3, "lerp std::lerp")
_enma_api_add(EXACT_1, "deg_to_rad rad_to_deg fract sign saturate ease_in ease_out "
              "ease_in_out is_nan is_inf is_finite std::isnan std::isinf "
              "std::isfinite random_seed")
_enma_api_add(EXACT_2, "log_base min max step rand_int random_gaussian")
_enma_api_add(EXACT_3, "clamp inverse_lerp smoothstep lerp_angle move_toward wrap approx_eq")
_enma_api_add(((5, 5),), "remap")
_enma_api_add(EXACT_0, "random_double random_bool")

# 3D Math > documented global quaternion and matrix factories.  Value-type
# constructors and member methods remain outside this free-function catalog.
_enma_api_add(EXACT_0, "quat_identity mat4_identity")
_enma_api_add(EXACT_1, "mat4_translation mat4_scale mat4_rotation_x mat4_rotation_y "
              "mat4_rotation_z mat4_from_quat")
_enma_api_add(EXACT_2, "quat_from_axis_angle mat4_rotation_axis")
_enma_api_add(EXACT_3, "quat_from_euler mat4_look_at")
_enma_api_add(((4, 4),), "mat4_perspective")
_enma_api_add(((6, 6),), "mat4_orthographic")

# Bits addon > documented global bit operations.
_enma_api_add(EXACT_1, "popcount popcount_i32 clz clz_i32 ctz ctz_i32 bswap bswap_i32 "
              "parity parity_i32 bit_reverse bit_reverse_i32 is_pow2 next_pow2 prev_pow2")
_enma_api_add(EXACT_2, "rotl rotl_i32 rotr rotr_i32 set_bit clear_bit toggle_bit test_bit "
              "align_up align_down")
_enma_api_add(EXACT_3, "extract_bits")
_enma_api_add(((4, 4),), "insert_bits")

# JSON addon > free construction/parsing functions (json_value members omitted).
_enma_api_add(EXACT_0, "json_object json_array")
_enma_api_add(EXACT_1, "json_parse")

# Atomic and Thread addons > free functions only.
_enma_api_add(EXACT_0, "memory_barrier read_barrier write_barrier yield_cpu hardware_threads")
_enma_api_add(EXACT_1, "sleep_us usleep sleep_ms Sleep")

# Time addon > clock, calendar, ISO, local-zone, and arithmetic free functions.
_enma_api_add(EXACT_0, "now_us now_ms now_ns unix_seconds mono_us local_now_us uptime_ms timezone_name")
_enma_api_add(((0, 1),), "utc_offset_seconds")
_enma_api_add(EXACT_1, "year month day hour minute second day_of_week day_of_year is_leap "
              "iso_format iso_parse iso_format_local")
_enma_api_add(EXACT_2, "days_in_month add_seconds add_days diff_us diff_ms diff_s")
_enma_api_add(EXACT_3, "from_ymd")
_enma_api_add(((6, 6),), "from_ymdhms")

# System addon > read-only language-library queries.
_enma_api_add(EXACT_0, "windows_version_major windows_version_minor windows_build_number windows_ubr "
              "windows_version_string cpu_vendor cpu_brand locale_name")
_enma_api_add(EXACT_1, "cpu_has")

# File addon.  The page states that every entry lives in std::filesystem;
# signatures are printed unqualified only because its examples open that namespace.
_enma_api_add(EXACT_1, "std::filesystem::file_read std::filesystem::file_read_bytes "
              "std::filesystem::exists std::filesystem::remove "
              "std::filesystem::remove_all std::filesystem::file_size "
              "std::filesystem::last_write_time std::filesystem::is_directory "
              "std::filesystem::create_directory std::filesystem::create_directories "
              "std::filesystem::dir_list std::filesystem::dir_walk")
_enma_api_add(EXACT_2, "std::filesystem::file_open std::filesystem::file_write "
              "std::filesystem::file_write_bytes std::filesystem::rename "
              "std::filesystem::copy_file")

# Keep only the public contract and avoid leaking grouping conveniences into
# wildcard imports used by small offline tools.

# ---- Perception API arities ------------------------------------------------

_PERCEPTION_API_ARITIES = {}


def _perception_api_add(names, *ranges):
    for name in names.split():
        if name in _PERCEPTION_API_ARITIES:
            raise ValueError("duplicate Perception API callable: " + name)
        _PERCEPTION_API_ARITIES[name] = tuple(ranges)


# perception api - lifecycle and routines: Output; Host information.
# Recurring-routine and unload control is deliberately excluded.
_perception_api_add("print println print_console", (1, 1))
_perception_api_add("get_username", (0, 0))

# perception api - input api: Mouse state; Keyboard state; Convenience queries.
_perception_api_add("""get_mouse_pos get_mouse_pos_desktop get_mouse_delta
     get_mouse_delta_desktop mouse_movement_received get_scroll_delta
     scrolled_up scrolled_down""", (0, 0))
_perception_api_add("is_hovered", (2, 2))
_perception_api_add("key_down key_raw_down key_fired key_toggle key_singlepress key_prev_down", (1, 1))
_perception_api_add("get_key_state get_key_name", (1, 1))
_perception_api_add("get_keys_down get_recent_key_input", (0, 0))
_perception_api_add("shift_down ctrl_down alt_down keys_down_count any_key_down", (0, 0))
_perception_api_add("key_combo contains_key", (2, 2))

# perception api - cpu api: CPU identification; Timing; Datetime helpers.
# set_thread_priority is a host-runtime mutation and is deliberately excluded.
_perception_api_add("""cpu_vendor cpu_brand rdtsc perf_time perf_frequency get_tickcount64
     now_millisecond""", (0, 0))
_perception_api_add("day_name month_name hour12 ampm", (1, 1))

# perception api - render api: Colors; 2D drawing; Batch drawing; Sprites;
# Drawing textures; 2D render targets.  Pointer overloads account for the
# wider batch/create ranges.  Render calls are documented in namespace render.
_perception_api_add("color", (0, 0), (4, 4))
_perception_api_add("render::color_from_rgba32", (1, 1))
_perception_api_add("render::draw_rect render::draw_rect_corners", (6, 6))
_perception_api_add("render::draw_rect_filled render::draw_rect_filled_corners", (5, 5))
_perception_api_add("render::draw_rect_outline_lines render::draw_line", (4, 4))
_perception_api_add("render::draw_circle", (5, 5))
_perception_api_add("render::draw_arc render::draw_four_corner_gradient", (7, 7))
_perception_api_add("render::draw_triangle", (6, 6))
_perception_api_add("render::draw_gradient_line", (4, 4))
_perception_api_add("render::draw_gradient_rect", (5, 5))
_perception_api_add("render::draw_polygon", (4, 5))
_perception_api_add("render::create_bitmap", (1, 2))
_perception_api_add("render::draw_bitmap", (5, 5))
_perception_api_add("render::draw_rects", (5, 7))
_perception_api_add("render::draw_rects_filled", (4, 6))
_perception_api_add("render::draw_lines", (3, 5))
_perception_api_add("render::draw_circles", (4, 6))
_perception_api_add("render::draw_sprite", (9, 10), (13, 13))
_perception_api_add("render::draw_texture", (5, 5), (8, 8), (10, 10))
_perception_api_add("render::set_2d_target", (1, 1))
_perception_api_add("render::reset_2d_target", (0, 0))

# perception api - render api: Text and fonts; Clipping and viewport.
_perception_api_add("render::draw_text", (7, 8))
_perception_api_add("render::get_text_size", (2, 5))
_perception_api_add("render::get_text_width render::get_text_height", (2, 2), (4, 4))
_perception_api_add("render::get_char_advance", (2, 2))
_perception_api_add("render::get_max_text_length", (3, 3))
_perception_api_add("render::create_font", (5, 5))
_perception_api_add("render::create_font_mem", (6, 7))
_perception_api_add("render::get_font18 render::get_font20 render::get_font24 render::get_font28", (0, 0))
_perception_api_add("render::clip_push", (2, 2))
_perception_api_add("render::clip_pop", (0, 0))
_perception_api_add("""render::get_view_size render::get_view_width render::get_view_height
     render::get_view_scale""", (0, 0))

# perception api - render api: Timing and info.
_perception_api_add("""render::get_fps render::get_frame_index render::get_gpu_name
     render::get_gpu_frame_ms render::get_render_thread_frame_ms
     render::create_gpu_timer""", (0, 0))
_perception_api_add("""render::destroy_gpu_timer render::gpu_timer_begin render::gpu_timer_end
     render::get_gpu_timer_ms""", (1, 1))
_perception_api_add("render::set_debug_name", (3, 3))

# perception api - gui api: Sidebar sections and vector-backed widgets.
# Handle methods are excluded; these are the documented bare free functions.
_perception_api_add("create_sidebar_section", (2, 2))
_perception_api_add("create_sidebar_separator", (0, 0))
_perception_api_add("create_options create_multi_options create_dropdown create_multi_dropdown", (4, 4))
_perception_api_add("create_list", (8, 8))
_perception_api_add("create_tabs", (3, 3))
_perception_api_add("create_table", (5, 5))

# perception api - gui api: Free widget value/vector operations.
_perception_api_add("get", (1, 1))
_perception_api_add("set", (2, 2))
_perception_api_add("set_items", (3, 3))
_perception_api_add("add_row", (2, 2))

# perception api - gui api: Frames; Layers; Custom widgets; Context menus.
_perception_api_add("create_frame create_default_frame create_draggable_frame create_popup", (4, 4))
_perception_api_add("get_focused_frame ui_is_focused", (0, 0))
_perception_api_add("anchor_or", (2, 2))
_perception_api_add("create_layer", (3, 3))
_perception_api_add("get_default_layer layer_count", (0, 0))
_perception_api_add("create_widget", (4, 4))
_perception_api_add("create_menu", (0, 0))

# perception api - gui api: File picker; Theme, toasts, and queries.
_perception_api_add("create_file_picker", (4, 4))
_perception_api_add("get_selected", (1, 1))
_perception_api_add("is_dark_theme gui_active", (0, 0))
_perception_api_add("set_dark_theme get_theme_color", (1, 1))
_perception_api_add("set_theme_color", (2, 2))
_perception_api_add("show_toast", (3, 3))

# perception api - sound api: Loading sounds; Global control.
# Move-only sound/playback member calls have no stable free-call spelling.
_perception_api_add("load_sound", (1, 1))
_perception_api_add("stop_all_sounds", (0, 0))

# ---- lint rules and shared parser ------------------------------------------

RULES = (
    'pragma',
    'cycle',
    'balance',
    'separator',
    'undeclared',
    'order',
    'const-order',
    'redeclared',
    'stmt',
    'arity',
    'member',
    'type-literal',
    'type-order',
    'delegate-ref',
    'tuple-param',
    'scope',
    'return',
    'call-type',
    'intrinsics',
    'api-arity',
)
# These rules consult the host-name inventory to remain conservative. Running one without that inventory is not a
# smaller successful check: it changes what the rule can prove, so the CLI reports INCOMPLETE.
API_RULES = frozenset(("undeclared", "arity", "scope", "call-type", "api-arity"))

LINE_MARK = re.compile(r'^#line[^\S\r\n]+(\d+)(?:[^\S\r\n]+"([^"]+)")?[^\S\r\n]*\r?$')
LINE_MARK_CODE = re.compile(r"^#line[^\S\r\n]+\d")
LINE_NUMBER_DIGITS_MAX = 64
INCLUDE_CANDIDATE = re.compile(r"^[^\S\r\n]*#[^\S\r\n]*include", re.M)
INCLUDE_DIRECTIVE = re.compile(r"^\s*#\s*include(?!\w)")
EXACT_INCLUDE = re.compile(r'^\s*#\s*include\s+"([^"\r\n]+)"\s*$')
IDENT = re.compile(r"[A-Za-z_]\w*")
UPPER = re.compile(r"[A-Z][A-Z0-9_]{2,}")
OPEN, CLOSE = "([{", ")]}"
NOT_NEWLINE = re.compile(r"[^\n]")
BRACKETS = re.compile(r"[(){}\[\];]")
_DEC_DIGITS = r"[0-9](?:'?[0-9])*"
_HEX_DIGITS = r"[0-9A-Fa-f](?:'?[0-9A-Fa-f])*"
_BIN_DIGITS = r"[01](?:'?[01])*"
_NUM_SUFFIX = r"(?:[A-Za-z_]\w*)?"
SYNTAX_NUMBER_BODY = (rf"(?:0[xX](?:(?:{_HEX_DIGITS}(?:\.(?:{_HEX_DIGITS})?)?|\.{_HEX_DIGITS})"
                      rf"[pP][+-]?{_DEC_DIGITS}|{_HEX_DIGITS}){_NUM_SUFFIX}|"
                      rf"0[bB]{_BIN_DIGITS}{_NUM_SUFFIX}|"
                      rf"(?:{_DEC_DIGITS}(?:\.(?:{_DEC_DIGITS})?)?|\.{_DEC_DIGITS})"
                      rf"(?:[eE][+-]?{_DEC_DIGITS})?{_NUM_SUFFIX})")
SYNTAX_TOKEN = re.compile(SYNTAX_NUMBER_BODY + r"|[A-Za-z_]\w*|"
                          r"::|->|=>|==|!=|<=|>=|&&|\|\||[^\s]")
SYNTAX_NUMBER = re.compile(SYNTAX_NUMBER_BODY + r"$")
SYNTAX_NUMBER_TOKEN = re.compile(rf"(?<![\w'.]){SYNTAX_NUMBER_BODY}(?![\w'.])")
EMPTY_ASSIGNMENT = re.compile(
    r"(?<![=!<>])=(?!=)(?:\s|[+\-!~*&])*(?:(?P<end>[,;)\]}=])|(?P<eof>\Z))"
)
SEPARATOR_BRACE_CANDIDATE = re.compile(r"}\s*{")
SEPARATOR_EMPTY_CANDIDATE = re.compile(r"(?:[{(,]\s*,|,\s*\))")
SEPARATOR_NUMBER_CANDIDATE = re.compile(
    rf"(?<![\w'.])(?P<left>{SYNTAX_NUMBER_BODY})(?P<gap>\s+)(?P<right>{SYNTAX_NUMBER_BODY})(?![\w'.])"
)
SEPARATOR_BRACE_OR_SEMICOLON = re.compile(r"[{};]")
BLOCK_DECL_WORDS = frozenset(("class", "enum", "namespace", "struct", "union"))
BLOCK_HEAD_WORDS = frozenset(("defer", "do", "else", "try"))
BLOCK_TAIL_WORDS = frozenset(("const", "final", "mutable", "noexcept", "override"))
# An annotation `[[offset(0x10)]]`, `[[nodiscard, maybe_unused]]`, `[[assume((x) > 0)]]`: its operand is metadata, not
# a call - `offset(` read as a call is an `undeclared` finding wherever no other declaration happens to be named offset.
_ATTR_ONE = r"[A-Za-z_][\w:]*\s*(?:\((?:[^()\n]|\([^()\n]*\))*\))?"
ATTRIBUTE = re.compile(rf"\[\[\s*{_ATTR_ONE}(?:\s*,\s*{_ATTR_ONE})*\s*\]\]")

# Enma keywords, built-in scalar types and the casts: never a declaration's name, never an undeclared use.
KEYWORDS = frozenset("""
if else for while do switch case default break continue return goto try catch throw defer
struct class enum union namespace using template typename typedef operator sizeof offsetof alignof decltype
const constexpr static inline mutable explicit virtual override final friend public private protected delegate mutex
new delete this true false nullptr auto void bool char wchar int8 int16 int32 int64 uint8 uint16 uint32 uint64
float32 float64 string wstring static_cast reinterpret_cast const_cast dynamic_cast static_assert
""".split())
# A statement's first word may not start a declaration, so a line starting with one is never read as one.
NOT_A_STATEMENT_HEAD = frozenset("""
if else for while do switch case default break continue return try catch throw defer template struct class enum union
namespace using public private protected delegate static_assert
""".split())

# `float64 vec3_length(` / `const int64 MAP_GRID =` / `std::vector<row_t> g_rows;` - a declaration at any indent.
DECL = re.compile(r"^\s*(?:(?:const|static|inline|mutable|explicit|virtual)\s+)*"
                  r"(?:[\w:]+(?:<[^;{}()]*>)?\s*[*&]*\s+)+"
                  r"([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*(?=[(=;,{])")
# A further declarator: `const int32 FIRST = 0, SECOND = 1;` (possibly wrapped at the comma).
MORE_DECL = re.compile(r",\s*([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*=(?!=)")
_TEMPLATE_PREFIX = r"template\s*<([^>]*)>"
TEMPLATE_HEAD = re.compile("^" + _TEMPLATE_PREFIX)
# The same shape is an infix expression unless the context supplies a declaration or the head names a type.
_DECL_PAIR = (r"(?:(?:const|constexpr|static|inline|mutable|explicit|virtual)\s+)*"
              r"(?P<type>(?!template\b)(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)(?:\s*<[^;{}()]*>)?"
              r"(?:(?P<indirect>\s*[*&]+\s*)|\s+)(?P<name>[A-Za-z_]\w*)\s*")
PARAM_DECL = re.compile(r"\s*" + _DECL_PAIR + r"(?=$|[)\[;,]|=(?!=)|:(?!:))")
STMT_DECL = re.compile(r"(?:^|(?<=[;{}]))[ \t]*(?:" + _TEMPLATE_PREFIX + r"\s*)?" + _DECL_PAIR
                       + r"(?=[(;,\[\{]|=(?!=))", re.M)
NEXT_DECL = re.compile(r"\s*[*&]*\s*([A-Za-z_]\w*)\s*(?=$|[(;,\[{]|=(?!=))")
# A closed template argument list can contain commas; an unmatched `<` may just be a comparison.
DECL_DELIMITER = re.compile(r"<[\w:,*&\s<>]*>|[,;(){}\[\]]")
LOOP_OR_CATCH = re.compile(r"\b(?:for|catch)\s*\(")
LAMBDA_HEAD = re.compile(r"\[[\w\s&,=]*\]\s*\(")
LAMBDA_BODY_TAIL = re.compile(r"\s*(?:mutable\s*)?(?:->\s*[\w:<>,*&\s]+)?\s*")
# A whole, unqualified `&name` argument: not an infix &, &&, member or namespace access.
ADDRESS_ARG = re.compile(r"[(,]\s*&\s*([A-Za-z_]\w*)\s*(?=[,)])")
# A tuple-returning function declaration, which the ordinary declaration pattern does not cover.
TUPLE_DECL = re.compile(r"^\s*\([\w:<>,\s*&]*\)\s+([A-Za-z_]\w*)\s*\(")
TYPE_DECL = re.compile(r"^\s*(?:struct|class|enum)\s+([A-Za-z_]\w*)")
USING_DECL = re.compile(r"^\s*using\s+(?!namespace\b)([A-Za-z_]\w*)")
DELEGATE_DECL = re.compile(r"^\s*delegate\s+[\w:<>,\s*&]+?([A-Za-z_]\w*)\s*\(")
ENUM_BODY = re.compile(r"\benum\s+(?:[\w:]+\s*)?(?::\s*[\w:]+\s*)?\{([^}]*)\}")
BINDING = re.compile(r"\bauto\s*\(([^)]*)\)")
# A file-scope function definition: `ret name(params) {`, at column 0, body and all.
FUNC_DEF = re.compile(r"^((?:[\w:]+(?:<[^;{}()]*>)?\s*[*&]*\s+)+|\([\w:<>,\s*&]*\)\s+)([A-Za-z_]\w*)\s*\(")
CONST_HEAD = re.compile(r"^const\s")
_CONST_TYPE = r"((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*(?:\s*<[^;{}()\n]*>)?\s*[*&]{0,2})"
_CONST_ARRAYS = r"((?:\s*\[[^\]\n]*\])*)"
EXTERN_CONST_DECL = re.compile(r"^extern\s+const\s+" + _CONST_TYPE + r"\s+([A-Za-z_]\w*)" + _CONST_ARRAYS
                               + r"\s*$")
CONST_DEFINITION = re.compile(r"^const\s+" + _CONST_TYPE + r"\s+([A-Za-z_]\w*)" + _CONST_ARRAYS
                              + r"\s*=")
# `NAME =` / `NAME[3] =` at the top level of a const statement.
DECLARATOR = re.compile(r"([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*=")

# The operators and openers a line may end on while its statement continues onto the next line, so `stmt` never reads
# a wrapped expression as a missing `;`.
CONTINUES = tuple("+-*/%=<>!&|^~?:,.([{;}#\\") + ('"',)

# ---- tier 2 (arity / member / type-literal / type-order / delegate-ref / tuple-param) ----

NUMERIC = frozenset("int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 bool".split())
FLOAT_REF = ("float32&", "float64&")
# A struct or class definition whose body declares fields and methods.
TYPE_BODY = re.compile(r"^(?:struct|class)\s+([A-Za-z_]\w*)\s*(?::[^{]*)?\{")
# A member function of a type body: indented, with a return type, its name right against its `(`.
MEMBER_FN = re.compile(r"^\s+(?:(?:const|static|inline|mutable|explicit|virtual|override)\s+)*"
                       r"(?:[\w:]+(?:<[^;{}()]*>)?\s*[*&]*\s+)+([A-Za-z_]\w*)\s*\(")
CALL_HEAD = re.compile(r"([A-Za-z_]\w*)\s*\(")
MEMBER_ACCESS = re.compile(r"([A-Za-z_]\w*)\s*\.\s*([A-Za-z_]\w*)")
BODY_TAIL = re.compile(r"\s*(?:const|override|noexcept)?\s*")
# Match tuple-returning functions at any indentation level, including methods.
TUPLE_ANY = re.compile(r"^[ \t]*\([\w:<>,\s*&]*\)\s+([A-Za-z_]\w*)\s*\(", re.M)
CAST_FN = re.compile(r"reinterpret_cast\s*<\s*(?:u?int64|void\s*\*)\s*>\s*\(\s*([A-Za-z_]\w*)\s*\)")
# Any `type name` pair, template and qualified types included: the `member` rule needs EVERY declaration of a name it
# reasons about, because one it cannot see is how it would invent a false positive.
TYPED_NAME = re.compile(r"(?:^|[(,;{]|\s)(?:const\s+)?((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*(?:\s*<[^;{}()\n]*>)?)"
                        r"\s*[*&]{0,2}\s+([A-Za-z_]\w*)\s*(?=[=;,)\[:{]|$)", re.M)
# A word that heads a statement is never the type of the name after it (`return x`, `delete p`, `case K`).
NOT_A_TYPE = NOT_A_STATEMENT_HEAD | frozenset(
    "new delete this operator sizeof offsetof alignof decltype const constexpr static inline mutable explicit virtual override "
    "final friend typedef typename goto auto".split())
NUM_TYPES = "|".join(sorted(NUMERIC))
STR_INIT = re.compile(rf"^\s*(?:(?:const|static|mutable)\s+)*({NUM_TYPES})\s+([A-Za-z_]\w*)"
                      r"\s*(?:\[[^\]]*\])?\s*=\s*(\"(?:[^\"\\]|\\.)*\")\s*;\s*$")
NUM_INIT = re.compile(r"^\s*(?:(?:const|static|mutable)\s+)*(std::string)\s+([A-Za-z_]\w*)"
                      r"\s*=\s*(-?\d[\w.]*)\s*;\s*$")
RET_STR = re.compile(r"^\s*return\s+(\"(?:[^\"\\]|\\.)*\")\s*;\s*$")
RET_NUM = re.compile(r"^\s*return\s+(-?\d[\w.]*)\s*;\s*$")
RETURN_STMT = re.compile(r"\breturn\b([^;]*);")
FLOW_DEPTH_MAX = 64
FUNCTION_MODIFIERS = frozenset("constexpr static inline mutable explicit virtual override final friend".split())


class LintInputError(ValueError):
    """A source or inventory could not be read safely enough to run the requested checks."""

    def __init__(self, path, reason):
        self.path, self.reason = str(path), reason
        super().__init__(f"{self.path}: {self.reason}")


class Finding:
    def __init__(self, rule, file, line, message):
        self.rule, self.file, self.line, self.message = rule, file, line, message

    def __str__(self):
        return f"{self.file}:{self.line}: {self.rule}: {self.message}"

    def as_dict(self):
        return {"rule": self.rule, "file": self.file, "line": self.line, "message": self.message}


def raw_literal_start(text, quote):
    """Include a true raw introducer in the literal span returned by lex (which begins at its quote)."""
    start = quote
    while start and (text[start - 1].isalnum() or text[start - 1] == "_"):
        start -= 1
    return start if text[start:quote] in RAW_PREFIXES else quote


def literal_ranges(text):
    """Literal byte ranges, widened to include an exact raw-string introducer."""
    return [(raw_literal_start(text, a), b) for kind, a, b in lex(text) if kind == "literal"]


def mask_literals(text, ranges=None):
    """`text` with every string and char literal turned into digits, positions and newlines kept. Masking to digits
    (not to spaces) leaves the line ending in a token, which is what `stmt` reads. For raw strings the lexer starts its
    literal span at the quote, so include only the exact lexical raw prefix; an ordinary symbol such as R000 stays code."""
    out, last = [], 0
    for a, b in literal_ranges(text) if ranges is None else ranges:
        out.append(text[last:a])
        out.append(NOT_NEWLINE.sub("0", text[a:b]))
        last = b
    out.append(text[last:])
    return "".join(out)


def mask_attributes(text):
    """`text` with every `[[...]]` annotation blanked to spaces, positions and newlines kept. Run on literal-masked text, so
    a `[[dll("...")]]` string cannot hide a `]]`."""
    return ATTRIBUTE.sub(lambda m: NOT_NEWLINE.sub(" ", m.group(0)), text)


class Unit:
    """A flattened closure ready to scan: comments stripped, literals masked, and the `#line` frames resolved into the
    (file, line) each bundle line came from. One file can appear in several frames - a file that includes another
    resumes after it - so lines are grouped by file name, not by frame."""

    def __init__(self, raw, entry_rel):
        stripped = strip_comments(raw)
        self.source_text = stripped
        self.src = stripped.split("\n")
        ranges = literal_ranges(stripped)
        self.literal_starts = [a for a, _ in ranges]
        self.literal_ends = [b for _, b in ranges]
        masked = mask_literals(stripped, ranges)
        masked_lines = masked.split("\n")
        self.where = []
        file, line = entry_rel, 1
        for source_line, masked_line in zip(self.src, masked_lines):
            # Read the filename from the source, but only when the literal-masked view proves `#line` starts in code.
            m = LINE_MARK.match(source_line) if LINE_MARK_CODE.match(masked_line) else None
            if m:
                digits = m.group(1)
                if len(digits) > LINE_NUMBER_DIGITS_MAX:
                    raise LintInputError(entry_rel, f"#line number exceeds {LINE_NUMBER_DIGITS_MAX} digits")
                line = int(digits)
                if m.group(2) is not None:
                    file = m.group(2)
                self.where.append((file, line))
                continue
            self.where.append((file, line))
            line += 1
        self.lines = mask_attributes(masked).split("\n")
        self.depth, self.files, self.file_lines = [], [], {}
        depth = 0
        for i, text in enumerate(self.lines):
            self.depth.append(depth)
            depth += line_delta(text)
            name = self.where[i][0]
            if name not in self.file_lines:
                self.files.append(name)
                self.file_lines[name] = []
            self.file_lines[name].append(i)
        self.text = "\n".join(self.lines)
        self.starts, at = [], 0
        for text in self.lines:
            self.starts.append(at)
            at += len(text) + 1
        self.stmts = None

    def at(self, i):
        return self.where[i]

    def line_of(self, offset):
        """The 0-based bundle line an offset into self.text falls on. By bisection, not by counting newlines: three
        rules walk every statement, and counting turned the walk quadratic (4.7 s of a 9.6 s run)."""
        return bisect.bisect_right(self.starts, offset) - 1

    def in_literal(self, offset):
        index = bisect.bisect_right(self.literal_starts, offset) - 1
        return index >= 0 and offset < self.literal_ends[index]

    def statements(self):
        """(offset, text) for every file-scope statement: a `;` at bracket depth 0, or a `{...}` block that closes back
        to it (a function body, a struct, a namespace). Enough to find file-scope declarations without parsing."""
        if self.stmts is None:
            self.stmts = list(self._split())
        return self.stmts

    def _split(self):
        depth, start = 0, 0
        for m in BRACKETS.finditer(self.text):
            ch, i = m.group(0), m.start()
            if ch in OPEN:
                depth += 1
            elif ch in CLOSE:
                depth -= 1
                if depth == 0 and ch == "}":
                    yield trim(start, self.text[start:i + 1])
                    start = i + 1
            elif depth == 0:
                yield trim(start, self.text[start:i])
                start = i + 1


def trim(start, text):
    """(offset, text) with the blank lines and `#line` frames flatten leaves in front of a statement dropped: the first
    declaration of every inlined file sits behind one, and a head that starts `#line` matches no declaration."""
    while True:
        nl = text.find("\n")
        if nl == -1 or (text[:nl].strip() and not text.startswith("#")):
            return start, text
        start, text = start + nl + 1, text[nl + 1:]


def uses(line, numeric_source=None):
    """(name, offset, is_call) for every identifier in `line` that names something in this scope: a member (`x.f`), a
    qualified name (`std::format`, `vk::f1`) and a namespace qualifier are all skipped, so the rules never have to know
    about them. When supplied, `numeric_source` has literals unmasked and excludes identifiers inside numeric tokens."""
    numbers = list(SYNTAX_NUMBER_TOKEN.finditer(numeric_source)) if numeric_source is not None else ()
    for m in IDENT.finditer(line):
        if any(number.start() <= m.start() < number.end() for number in numbers):
            continue
        i = m.start() - 1
        while i >= 0 and line[i] in " \t":
            i -= 1
        if i >= 0 and (line[i] == "." or (i and line[i - 1:i + 1] in ("->", "::"))):
            continue
        j = m.end()
        while j < len(line) and line[j] in " \t":
            j += 1
        if line[j:j + 2] == "::":
            continue
        yield m.group(0), m.start(), line[j:j + 1] == "("


def declared_names(unit):
    """Every name the closure declares anywhere, at any depth: file-scope functions and consts, struct fields, enum
    members, parameters, locals, loop and binding variables. Deliberately a superset with no scoping - the `undeclared`
    rule asks whether a name exists AT ALL, and a name declared in one function silencing a use in another is a
    missed finding, never a false one."""
    names, types, param_starts = set(), set(), set()
    for i, line in enumerate(unit.lines):
        head = line.lstrip()
        if not head or head[0] in "#/":
            continue
        for pattern in (TYPE_DECL, USING_DECL, DELEGATE_DECL, TUPLE_DECL):
            m = pattern.match(line)
            if not m:
                continue
            names.add(m.group(1))
            if pattern is not TUPLE_DECL:
                types.add(m.group(1))
            if pattern in (DELEGATE_DECL, TUPLE_DECL):
                param_starts.add(unit.starts[i] + m.end())
        template = TEMPLATE_HEAD.match(head)
        if template:
            for part in split_params(template.group(1)):
                if m := PARAM_DECL.match(part):
                    names.add(m['name'])
                    if m['type'] in ('class', 'typename'):
                        types.add(m['name'])
    text = unit.text
    for m in statement_declarations(text):
        if not declaration_type(m, types):
            continue
        names.add(m['name'])
        if text[m.end()] == '(':
            param_starts.add(m.end() + 1)
        elif text[m.end()] != ';':
            names.update(further_names(text, m.end()))
    for m in LOOP_OR_CATCH.finditer(text):
        if d := PARAM_DECL.match(text, m.end()):
            if declaration_type(d, types):
                names.add(d['name'])
                if text[d.end():d.end() + 1] not in (':', ')'):
                    names.update(further_names(text, d.end()))
    lambda_starts = {m.end() for m in LAMBDA_HEAD.finditer(text)}
    for start in param_starts | lambda_starts:
        end = paren_end(text, start)
        if end == len(text):
            continue
        after = BODY_TAIL.match(text, end + 1).end()
        tail = text[after:after + 1]
        definition = tail == '{'
        if not definition and start not in param_starts:
            continue  # A subscript followed by a call is not a lambda.
        if tail == ',':
            names.update(further_names(text, after))
        # Unlike a definition, `T x(...)` can initialize a variable. Check its ambiguous pairs against known types.
        for part in split_params(text[start:end]):
            if (m := PARAM_DECL.match(part)) and (definition or declaration_type(m, types)):
                names.add(m['name'])
    for m in ENUM_BODY.finditer(text):
        names.update(IDENT.findall(m.group(1)))
    for m in BINDING.finditer(text):
        names.update(IDENT.findall(m.group(1)))
    return names - KEYWORDS


def statement_declarations(text):
    """A newline inside parentheses or brackets does not start a declaration, but an inner block can."""
    stack = []
    brackets = BRACKETS.finditer(text)
    token = next(brackets, None)
    for decl in STMT_DECL.finditer(text):
        while token is not None and token.start() < decl.start():
            ch = token[0]
            if ch in OPEN:
                stack.append(ch)
            elif stack and (stack[-1] + ch) in ('()', '[]', '{}'):
                stack.pop()
            token = next(brackets, None)
        if not stack or stack[-1] == '{':
            yield decl


def declaration_type(match, types):
    kind = match['type']
    # At a statement boundary even `n * VALUE;` can be an expression; only trust an indirect declarator after a type.
    return kind == 'auto' or (kind not in NOT_A_TYPE and
                              (not match['indirect'] or kind.rsplit('::', 1)[-1] in types or
                               kind in NUMERIC or kind in ('void', 'char', 'wchar', 'string', 'wstring') or
                               kind.startswith('std::')))


def further_names(text, start):
    """Additional declarators end at the statement's semicolon, not at a comma inside an initializer."""
    stack = []
    for m in DECL_DELIMITER.finditer(text, start):
        ch = m[0]
        if ch in OPEN:
            stack.append(ch)
        elif stack and (stack[-1] + ch) in ('()', '[]', '{}'):
            stack.pop()
        elif not stack:
            if ch in ';)}':
                break
            if ch == ',' and (decl := NEXT_DECL.match(text, m.end())):
                yield decl.group(1)


def file_scope(unit):
    """What each file declares at file scope, in flatten order: name -> [(file, line, offset)]. The order is what the
    `order` and `const-order` rules compare against."""
    table, met = {}, set()
    for offset, text in unit.statements():
        head = text.lstrip()
        if not head or head.startswith("#"):
            continue
        line = unit.line_of(offset + len(text) - len(text.lstrip()))
        name = None
        for pattern in (TYPE_DECL, USING_DECL, DELEGATE_DECL, TUPLE_DECL, DECL):
            m = pattern.match(head)
            if m:
                name = m.group(1)
                break
        file, at = unit.at(line)
        names = [name] if name and name not in KEYWORDS else []
        if m and pattern is DECL:
            names.extend(further_names(head, m.end()))
        for one in names:
            if (file, at, one) not in met:              # one declaration, however many frames show it
                met.add((file, at, one))
                table.setdefault(one, []).append((file, at, offset))
    return table


def rule_balance(unit, state):
    """Unbalanced {} () [] per file: the `expected ) got eof` class. Reported where the imbalance is first visible -
    the line a closer has nothing to close, or the file's last line when something is left open."""
    out = []
    for rel in unit.files:
        stack, bad = [], None
        for i in unit.file_lines[rel]:
            if unit.lines[i].startswith("#"):
                continue
            for pos, ch in enumerate(unit.lines[i]):
                if ch in OPEN:
                    stack.append((ch, i))
                elif ch in CLOSE:
                    if not stack:
                        bad = bad or Finding("balance", rel, unit.at(i)[1], f"expected nothing, got `{ch}`")
                        break
                    want = OPEN[CLOSE.index(ch)]
                    if stack[-1][0] != want:
                        bad = bad or Finding("balance", rel, unit.at(i)[1],
                                             f"expected `{CLOSE[OPEN.index(stack[-1][0])]}` got `{ch}`")
                    stack.pop()
            if bad:
                break
        if bad:
            out.append(bad)
        elif stack:
            ch, i = stack[0]
            out.append(Finding("balance", rel, unit.at(i)[1],
                               f"expected `{CLOSE[OPEN.index(ch)]}` got eof - `{ch}` opened here is never closed"))
    return out


def separator_statement_head(recent):
    """Tokens since the current statement or block boundary, in source order."""
    head = []
    for token in reversed(recent):
        if token in (";", "{", "}", "="):
            break
        head.append(token)
    head.reverse()
    return head


def separator_block_kind(recent, stack):
    """Recognize Enma's contextual block keywords only in their declaration/accessor grammar."""
    head = separator_statement_head(recent)
    if len(head) >= 2 and head[0] == "interface" and IDENT.fullmatch(head[1]):
        return "interface"
    if len(head) >= 3 and head[0] == "property" and IDENT.fullmatch(head[-1]):
        return "property"
    if (len(head) == 1 and head[0] in ("get", "set") and stack and
            stack[-1][SF_KIND] == "property"):
        return "accessor"
    return ""


def separator_initializer_open(recent, stack, block_kind=""):
    """Whether the current `{` opens a braced initializer rather than a compound body.

    `recent` contains already-masked lexical tokens. The deliberately small classifier accepts the C++/Enma list
    introductions that can own sibling braced entries, while function/control/lambda/type bodies stay ordinary blocks.
    """
    previous = recent[-1] if recent else ""
    parent = stack[-1] if stack else None
    if (parent and parent[SF_OPEN] == "{" and parent[SF_INITIALIZER] and
            (parent[SF_PENDING] or previous in ("{", ",", "}"))):
        return True
    if previous == "=" or previous == "return":
        return True
    if previous == "=>":
        return False
    if parent and parent[SF_OPEN] == "(" and previous in ("(", ","):
        return True                                  # a braced call argument: take({ {1}, {2} })
    if previous in ("(", ","):
        return False
    if previous == ")":
        return False                                 # function, lambda and control-flow bodies
    if previous == "]":
        return False                                 # `[] {}` / `[&] {}` lambdas, not array contents
    if previous in BLOCK_HEAD_WORDS:
        return False                                 # `else {}`, `do {}` and `try {}` are compound bodies
    if block_kind:
        return False

    # A named type/namespace body is a block even though it also ends in an identifier (or `>`); an aggregate
    # declaration/temporary has no such head and is a direct-list initializer.
    head = separator_statement_head(recent)
    if any(token in BLOCK_DECL_WORDS for token in head) or ("->" in head and ")" in head):
        return False
    if previous in BLOCK_TAIL_WORDS and len(recent) > 1 and recent[-2] in (")", "]"):
        return False
    return bool(IDENT.fullmatch(previous) or previous == ">")


SF_OPEN, SF_INITIALIZER, SF_PENDING, SF_LAST, SF_NUMBER, SF_BAD_COMMA, SF_KIND = range(7)


def separator_frame(opening, initializer=False, kind=""):
    return [opening, initializer, False, None, False, False, kind]


def separator_report(out, unit, token, message):
    file, line = unit.at(unit.line_of(token.start()))
    out.append(Finding("separator", file, line, message))


def separator_char_initializer(text, opens):
    """Cheap iterative brace-opener classification for the prefilter; uncertain shapes run the token walk."""
    index = len(opens) - 1
    while index >= 0:
        opening = opens[index]
        cursor = opening
        while cursor and text[cursor - 1].isspace():
            cursor -= 1
        if not cursor:
            return False
        previous = text[cursor - 1]
        if previous == "=":
            return cursor < 2 or text[cursor - 2] != "="       # `=> {}` is an arrow-lambda body
        if previous in ")]":
            return False
        if previous == "{":
            index -= 1
            continue
        if previous in "(,":
            return True
        if previous == ">":
            return cursor < 2 or text[cursor - 2] != "="
        end = cursor
        start = end
        while start and (text[start - 1].isalnum() or text[start - 1] == "_"):
            start -= 1
        if start == end:
            return False
        word = text[start:end]
        if word == "return":
            return True
        if word in BLOCK_HEAD_WORDS:
            return False
        boundary = max(text.rfind(mark, 0, start) for mark in ";{}=")
        prefix = text[boundary + 1:start]
        if "->" in prefix:
            return False
        return not any(re.search(rf"\b{kind}\b", prefix) for kind in BLOCK_DECL_WORDS)
    return False


def separator_complex_candidate(unit):
    """Cheap fail-open prefilter: the full token walk is unnecessary when none of its grammar faults can occur."""
    text = unit.text
    if SEPARATOR_BRACE_CANDIDATE.search(text) or SEPARATOR_EMPTY_CANDIDATE.search(text):
        return True
    for match in SEPARATOR_NUMBER_CANDIDATE.finditer(text):
        line_start = text.rfind("\n", 0, match.start()) + 1
        if text[line_start:match.start()].lstrip().startswith("#"):
            continue
        if (separator_source_number(unit, match, "left") and
                separator_source_number(unit, match, "right")):
            return True
    opens = []
    for match in SEPARATOR_BRACE_OR_SEMICOLON.finditer(text):
        value = match.group(0)
        if value == "{":
            opens.append(match.start())
        elif value == "}":
            if opens:
                opens.pop()
        elif opens and separator_char_initializer(text, opens):
            return True
    return False


def separator_source_number(unit, token, group=0):
    start, end = token.span(group)
    return (not unit.in_literal(start) and
            bool(SYNTAX_NUMBER.fullmatch(unit.source_text[start:end])))


def rule_separator(unit, state):
    """High-confidence missing/empty separators in initializer and argument grammar, plus an assignment with no RHS."""
    out, bad_assignment_ends = [], set()
    for match in EMPTY_ASSIGNMENT.finditer(unit.text):
        equals = match.start()
        before = equals - 1
        while before >= 0 and unit.text[before].isspace():
            before -= 1
        if before >= 0 and unit.text[before] == "[":
            continue                                 # a lambda's `[=]` capture is not an assignment
        end = match.group("end")
        offset = match.start("end") if end is not None else equals
        file, line = unit.at(unit.line_of(offset))
        message = (f"expected an assignment expression before `{end}`" if end is not None else
                   "expected an assignment expression after `=` before eof")
        out.append(Finding("separator", file, line, message))
        if end is not None:
            bad_assignment_ends.add(offset)

    if not separator_complex_candidate(unit):
        return out

    stack, recent, root = [], deque(maxlen=24), separator_frame("")
    pairs = {")": "(", "]": "[", "}": "{"}
    for token in SYNTAX_TOKEN.finditer(unit.text):
        value = token.group(0)
        frame = stack[-1] if stack else root

        if frame[SF_OPEN] == "{" and frame[SF_INITIALIZER] and frame[SF_PENDING]:
            if value == "{":
                separator_report(out, unit, token,
                                 "expected `,` before `{` - this sibling braced initializer entry starts here")
            frame[SF_PENDING] = False

        # Masked literals also look numeric, so confirm this token is a number in the source before comparing siblings.
        is_number = (frame[SF_OPEN] == "{" and frame[SF_INITIALIZER] and
                     separator_source_number(unit, token))
        if frame[SF_OPEN] == "{" and frame[SF_INITIALIZER]:
            if value == "," and frame[SF_LAST] in (None, ","):
                separator_report(out, unit, token, "empty braced initializer entry before `,`")
                frame[SF_BAD_COMMA] = True
            elif value == ";" and token.start() not in bad_assignment_ends:
                separator_report(out, unit, token, "expected `,` before `;` in braced initializer")
            elif is_number and frame[SF_NUMBER]:
                separator_report(out, unit, token,
                                 f"expected `,` before numeric initializer element `{value}`")
        elif frame[SF_OPEN] == "(":
            if value == "," and frame[SF_LAST] in (None, ","):
                separator_report(out, unit, token, "empty argument before `,`")
                frame[SF_BAD_COMMA] = True
            elif value == ")" and frame[SF_LAST] == "," and not frame[SF_BAD_COMMA]:
                separator_report(out, unit, token, "empty argument before `)`")

        if value in "([":
            frame[SF_LAST], frame[SF_NUMBER], frame[SF_BAD_COMMA] = value, False, False
            stack.append(separator_frame(value))
        elif value == "{":
            frame[SF_LAST], frame[SF_NUMBER], frame[SF_BAD_COMMA] = value, False, False
            kind = separator_block_kind(recent, stack)
            stack.append(separator_frame(value, separator_initializer_open(recent, stack, kind), kind))
        elif value in pairs:
            if stack and stack[-1][SF_OPEN] == pairs[value]:
                stack.pop()
                parent = stack[-1] if stack else root
                parent[SF_LAST], parent[SF_NUMBER], parent[SF_BAD_COMMA] = value, False, False
                if value == "}" and parent[SF_OPEN] == "{" and parent[SF_INITIALIZER]:
                    parent[SF_PENDING] = True
            else:
                stack.clear()                       # `balance` owns malformed nesting; this rule fails closed.
                root = separator_frame("")
        else:
            frame[SF_LAST], frame[SF_NUMBER] = value, is_number
            if value != ",":
                frame[SF_BAD_COMMA] = False
        recent.append(value)
    return out


def rule_undeclared(unit, state):
    """Check calls, UPPER_SNAKE names and bare address arguments, not arbitrary lower-case variables. This rule checks
    closure-wide name presence, not scope, target kind (function vs. data), or callback signature."""
    if not state["api"] or state.get("bundle_errors"):
        return []  # Without the host catalog or the full include closure, a missing name proves nothing.
    known = state["known"] | state["api"]
    out, seen = [], set()

    def report(i, name, is_call):
        if name in KEYWORDS or name in known or unit.lines[i].startswith("#"):
            return
        file, at = unit.at(i)
        if (file, at, name) not in seen:
            seen.add((file, at, name))
            what = f"undefined function '{name}'" if is_call else f"undefined symbol '{name}'"
            out.append(Finding("undeclared", file, at, what))

    for i, line in enumerate(unit.lines):
        if line.startswith("#"):
            continue
        for name, _, is_call in uses(line, unit.src[i]):
            if is_call or UPPER.fullmatch(name):
                report(i, name, is_call)
    for m in ADDRESS_ARG.finditer(unit.text):
        report(unit.line_of(m.start(1)), m.group(1), False)
    return out


def template_params(head):
    """The template's parameter names, and the names of its function's parameters whose type mentions one - the values
    that make a call DEPENDENT, which is the other half of the diagnostic's wording."""
    m = TEMPLATE_HEAD.match(head)
    if not m:
        return set()
    types = {IDENT.findall(part)[-1] for part in m.group(1).split(",") if IDENT.findall(part)}
    rest = head[m.end():]
    if "(" not in rest:
        return types
    args = rest[rest.index("(") + 1:]
    names = set(types)
    for part in args[:match_paren(args)].split(","):
        words = IDENT.findall(part)
        if len(words) > 1 and types & set(words[:-1]):
            names.add(words[-1])
    return names


def declared_inside(text):
    """The names a template body declares itself - a local named like a later function is not a use of it."""
    names = set()
    for line in text.split("\n")[1:]:
        m = DECL.match(line)
        if m:
            names.add(m.group(1))
        if "=" in line:
            names.update(MORE_DECL.findall(line))
    return names


def dependent_call(text, name, deps):
    """Whether `name` is called anywhere in `text` with a dependent argument. Such a call is resolved at instantiation,
    which is exactly what "does not depend on a template parameter" excludes, so it may sit above its declaration."""
    for m in re.finditer(rf"\b{re.escape(name)}\s*\(", text):
        args = text[m.end():]
        if deps & set(IDENT.findall(args[:match_paren(args)])):
            return True
    return False


def const_declaration_index(unit):
    """Exact file/name/type positions for the one forward declaration shape Enma evidence confirms."""
    externs, definitions = {}, {}
    for offset, text in unit.statements():
        head = text.lstrip()
        match = EXTERN_CONST_DECL.fullmatch(head)
        target = externs
        if not match:
            match = CONST_DEFINITION.match(head)
            target = definitions
        if not match:
            continue
        file = unit.at(unit.line_of(offset + len(text) - len(head)))[0]
        kind = "".join(match.group(1).split())
        declarator = "".join(match.group(3).split())
        target.setdefault((file, match.group(2), kind, declarator), []).append(offset)
    return externs, definitions


def compatible_extern_const(externs, definitions, file, name, before, after):
    """A same-file, same-type `extern const` above the template and definition below it."""
    for (owner, declared, kind, declarator), offsets in externs.items():
        if owner != file or declared != name or not any(at < before for at in offsets):
            continue
        if any(at >= after for at in definitions.get((file, name, kind, declarator), ())):
            return True
    return False


def rule_order(unit, state):
    """The `#line` trap: a name used in a `template<...>` body must be declared above it WITHIN THE SAME FILE. Cross-file
    order is free - every file is its own `#line` frame - so only a declaration in the template's own file, below it,
    is a finding. A dependent call is not: `cs_skip_seek` calling `cs_speed_hold(mem, ...)` below it compiles, because
    `mem` has the template's own parameter type and the call is resolved when the template is instantiated. A compatible
    same-file `extern const` declaration above the template also makes its later definition visible."""
    out = []
    externs, definitions = const_declaration_index(unit)
    for offset, text in unit.statements():
        head = text.lstrip()
        if not head.startswith("template"):
            continue
        start, stop = unit.line_of(offset), unit.line_of(offset + len(text))
        file = unit.at(start)[0]
        deps = template_params(head)
        for name in sorted(set(IDENT.findall(text)) - KEYWORDS - deps - declared_inside(text)):
            decls = [d for d in state["file_scope"].get(name, ()) if d[0] == file]
            # A declaration inside the template's own statement is the template itself, not a later name.
            if any(d[2] < offset + len(text) for d in decls):
                continue
            where = [d for d in decls if d[2] >= offset + len(text)]
            if (not where or dependent_call(text, name, deps) or
                    compatible_extern_const(externs, definitions, file, name, offset, offset + len(text))):
                continue
            use = next((i for i in range(start, stop + 1)
                        if re.search(rf"\b{re.escape(name)}\b", unit.lines[i])), start)
            out.append(Finding("order", file, unit.at(use)[1],
                               f"`{name}` is not declared and does not depend on a template parameter - a name used in "
                               f"a template must be visible where the template is defined (declared at {file}:"
                               f"{where[0][1]}, below this template)"))
    return out


def rule_const_order(unit, state):
    """A file-scope const whose initializer names a const defined LATER in flatten order. Consts initialize in that
    order, so the alias reads an empty value - and the compile passes, which is what makes it worth a rule."""
    out, order, consts = [], {}, []
    for offset, text in unit.statements():
        head = text.lstrip()
        if not CONST_HEAD.match(head) or "=" not in head or "(" in head.split("=")[0]:
            continue
        for name, init in split_declarators(head):
            if name in KEYWORDS:
                continue
            order.setdefault(name, offset)
            consts.append((name, offset, init))
    for name, offset, init in consts:
        file, at = unit.at(unit.line_of(offset))
        for used, _, _ in uses(init):
            if used in KEYWORDS or used == name:
                continue
            other = order.get(used)
            if other is None or other <= offset:
                continue
            where = unit.at(unit.line_of(other))
            out.append(Finding("const-order", file, at,
                               f"`{name}` is initialized from `{used}`, which is defined later in flatten order "
                               f"({where[0]}:{where[1]}) - file-scope consts initialize in include order, so "
                               f"`{used}` is still empty here"))
    return out


def split_declarators(statement):
    """(name, initializer) for each declarator of a file-scope const statement, so `const int32 A = 0, B = A;` is two.
    Commas inside (), {} or <> belong to the initializer, not to the next declarator."""
    out, depth, start = [], 0, 0
    for i, ch in enumerate(statement):
        if ch in OPEN or ch == "<":
            depth += 1
        elif ch in CLOSE or ch == ">":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            out.append(statement[start:i])
            start = i + 1
    out.append(statement[start:])
    pairs = []
    for part in out:
        m = DECLARATOR.search(part)
        if m:
            pairs.append((m.group(1), part[m.end():]))
    return pairs


def declaration_kind(head):
    """(name, kind, key) of a file-scope statement - func / const / var / type - or (None, None, None). A function's
    key carries its parameter types, so an overload is a different declaration; everything else is keyed by name
    alone, because Enma has one of each."""
    for pattern, kind in ((TYPE_DECL, "type"), (USING_DECL, "type"), (DELEGATE_DECL, "type"), (TUPLE_DECL, "func")):
        m = pattern.match(head)
        if m:
            return m.group(1), kind, m.group(1)
    m = DECL.match(head)
    if not m or m.group(1) in KEYWORDS:
        return None, None, None
    name = m.group(1)
    if FUNC_DEF.match(head) and "{" in head and head.index("(") < head.index("{"):
        params = head[head.index("(") + 1:]
        return name, "func", (name, param_types(params[:match_paren(params)]))
    return name, "const" if head.startswith("const") else "var", name


def rule_redeclared(unit, state):
    """One name declared twice at file scope: two function definitions with the same parameter types (Enma's "is
    already declared at ... with the same parameter types"), or two consts / types / globals of one name ("redefinition
    of a constant"). An overload differs in its parameter types and does
    not count; templates are skipped, since telling two instantiations apart needs a compiler."""
    out, seen = [], {}
    for offset, text in unit.statements():
        head = text.lstrip()
        if head.startswith("template"):
            continue
        name, kind, key = declaration_kind(head)
        if name is None or (kind == "func" and "{" not in head):
            continue                                   # a prototype is not a definition
        file, at = unit.at(unit.line_of(offset))
        first = seen.setdefault((kind, key), (file, at))
        if first == (file, at):
            continue                                   # the same file:line met again is not a second declaration
        if kind == "func":
            what = (f"`{name}` is already declared at {first[0]}:{first[1]} with the same parameter types, so this "
                    f"declaration redeclares it")
        elif kind == "type":
            what = f"redefinition of struct/class '{name}' (first declared at {first[0]}:{first[1]})"
        else:
            what = f"redefinition of {name} (first declared at {first[0]}:{first[1]})"
        out.append(Finding("redeclared", file, at, what))
    return out


def match_paren(text):
    depth = 1
    for i, ch in enumerate(text):
        depth += 1 if ch == "(" else -1 if ch == ")" else 0
        if depth == 0:
            return i
    return len(text)


def param_types(params):
    """A parameter list as a comparable tuple of types: the parameter names, the whitespace and any default dropped."""
    out, depth, start = [], 0, 0
    for i, ch in enumerate(params + ","):
        if ch in OPEN or ch == "<":
            depth += 1
        elif ch in CLOSE or ch == ">":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            out.append(params[start:i])
            start = i + 1
    types = []
    for part in out:
        part = part.split("=")[0].strip()
        if not part:
            continue
        words = part.replace("*", " * ").replace("&", " & ").split()
        if len(words) > 1 and IDENT.fullmatch(words[-1]) and words[-1] not in KEYWORDS:
            words = words[:-1]
        types.append("".join(words))
    return tuple(types)


def rule_stmt(unit, state):
    """The `expected ; got .` / `expected ; got identifier` class: inside a body, a line whose statement ends without a
    `;` and whose next line starts a new one at the same depth. Conservative by construction - a line that could be a
    wrapped expression (it ends on an operator, a comma or an opener) or a control statement is never read as one."""
    out = []
    for rel in unit.files:
        idx = [i for i in unit.file_lines[rel] if unit.lines[i].strip() and not unit.lines[i].startswith("#")]
        for a, b in zip(idx, idx[1:]):
            here, nxt = unit.lines[a].strip(), unit.lines[b].strip()
            if here.endswith(CONTINUES):
                continue
            if nxt.startswith(CONTINUES[:-1]) and not nxt.startswith("."):
                continue
            if unit.depth[a] < 1 or unit.depth[b] != unit.depth[a] or line_delta(unit.lines[a]) != 0:
                continue
            if first_word(here) in NOT_A_STATEMENT_HEAD or first_word(nxt) in NOT_A_STATEMENT_HEAD:
                continue
            if not (nxt.startswith(".") or IDENT.match(nxt)):
                continue
            got = "." if nxt.startswith(".") else "identifier"
            out.append(Finding("stmt", rel, unit.at(b)[1], f"expected ; got {got}"))
    return out


def line_delta(line):
    """How much a line changes the bracket depth."""
    return sum(line.count(c) for c in OPEN) - sum(line.count(c) for c in CLOSE)


def first_word(text):
    m = IDENT.match(text)
    return m.group(0) if m else ""


def head_params(head):
    """(name, parameter text) of a function-shaped declaration head, or (None, None). The parameter list is the paren
    AFTER the name, which for a tuple return is not the first one on the line."""
    m = TEMPLATE_HEAD.match(head)
    rest = head[m.end():].lstrip() if m else head
    for pattern in (TUPLE_DECL, FUNC_DEF):
        fm = pattern.match(rest)
        if not fm:
            continue
        name = fm.group(fm.lastindex)
        if name in KEYWORDS:
            return None, None
        args = rest[fm.end():]
        return name, args[:match_paren(args)]
    return None, None


def split_params(params):
    """The top-level parameters of a declaration: a comma inside (), [], {} or <> belongs to the parameter it is in."""
    out, depth, start = [], 0, 0
    for i, ch in enumerate(params + ","):
        if ch in OPEN or ch == "<":
            depth += 1
        elif ch in CLOSE or ch == ">":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            out.append(params[start:i])
            start = i + 1
    return [p for p in out if p.strip()]


def arity_of(params):
    """(fewest, most) arguments a call may pass: Enma does have default arguments , so a declaration
    covers a RANGE, and a call inside it is right."""
    parts = split_params(params)
    return len([p for p in parts if "=" not in p]), len(parts)


def count_args(text, angles):
    """How many top-level arguments a call's parenthesis holds. Counted BOTH with and without `<>` as nesting, because
    neither reading is safe alone: `f(a < b, c)` is two arguments and `f(std::map<int, int>())` is one, and a rule that
    picks one reading invents a false positive on the other. A finding needs both readings to disagree with the
    declaration."""
    n, depth, seen = 0, 0, False
    for ch in text:
        if ch in OPEN or (angles and ch == "<"):
            depth += 1
        elif ch in CLOSE or (angles and ch == ">"):
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            n += 1
        seen = seen or not ch.isspace()
    return n + 1 if seen else 0


def paren_end(text, i):
    """The offset of the `)` closing the parenthesis whose first inside character is at `i`, scanned IN PLACE: slicing
    the rest of a 3 MB bundle at every call site turns a whole-text walk quadratic (the same trap `line_of` fixed)."""
    depth = 1
    for j in range(i, len(text)):
        if text[j] == "(":
            depth += 1
        elif text[j] == ")":
            depth -= 1
            if depth == 0:
                return j
    return len(text)


def own_name(text, i, end):
    """Whether the identifier at [i, end) names something in this scope, as `uses` asks it of a line: a member
    (`x.f`, `a[i].f`), a qualified name and a namespace qualifier are all somebody else's name."""
    j = i - 1
    while j >= 0 and text[j] in " \t\n":
        j -= 1
    if j >= 0 and (text[j] in ".])>" or text[j - 1:j + 1] in ("->", "::")):
        return False
    return text[end:end + 2] != "::"


def call_at(text, end):
    """The offset just inside a call's parenthesis if the identifier ending at `end` is called, else -1."""
    j = end
    while j < len(text) and text[j] in " \t\n":
        j += 1
    return j + 1 if text[j:j + 1] == "(" else -1


def scan_bodies(unit):
    """(return-type token, name, name offset, body start, body end) for every function and method body: an
    `ident(...)` whose parenthesis closes into a `{`. A control statement is excluded by its keyword and a call by the
    `)` or operator that follows it, so what is left is a definition - which is what gives the `member` rule its
    scopes. The name offset is kept because a scope starts at the PARAMETER LIST, not at the brace."""
    text, out = unit.text, []
    for m in CALL_HEAD.finditer(text):
        name = m.group(1)
        if name in KEYWORDS:
            continue
        close = paren_end(text, m.end())
        tail = BODY_TAIL.match(text, close + 1)
        at = tail.end()
        if text[at:at + 1] != "{":
            continue
        depth = 0
        for i in range(at, len(text)):
            if text[i] == "{":
                depth += 1
            elif text[i] == "}":
                depth -= 1
                if depth == 0:
                    line = unit.line_of(m.start())
                    before = unit.lines[line][:m.start() - unit.starts[line]].split()
                    while before and before[-1] in FUNCTION_MODIFIERS:
                        before.pop()
                    ret = before[-1].strip("*&") if before else ""
                    out.append((ret, name, m.start(), at, i))
                    break
    return out


def tables(unit, state):
    """The declaration tables the tier-2 rules share, built on first use so a `--rules undeclared` run does not pay for
    them: arity ranges and parameter types per free function, every type's member names and the method names, and the
    function bodies. A member set is every identifier in the type's body - a SUPERSET, so an unparsed field can only
    cost a finding, never invent one."""
    if "arity" in state:
        return state
    arity, sigs, methods, members = {}, {}, set(), {}
    for _, text in unit.statements():
        head = text.lstrip()
        if head.startswith("#"):
            continue
        m = TYPE_BODY.match(head)
        if m:
            body = head[head.index("{") + 1:]
            members.setdefault(m.group(1), set()).update(IDENT.findall(body))
            for line in body.split("\n"):
                fn = MEMBER_FN.match(line)
                if fn and first_word(line.lstrip()) not in NOT_A_STATEMENT_HEAD:
                    methods.add(fn.group(1))
            continue
        name, params = head_params(head)
        if name is None:
            continue
        arity.setdefault(name, set()).add(arity_of(params))
        sigs.setdefault(name, []).append(param_types(params))
    state.update({"arity": arity, "sigs": sigs, "methods": methods, "members": members,
                  "bodies": scan_bodies(unit)})
    return state


def rule_arity(unit, state):
    """A call whose argument count matches no declaration of that name: Enma's "f() expects N argument(s), got M".
    Only a FREE function declared in the closure is checked. A name a type body also declares as a method is skipped
    whole - a method call resolves against its object, which this tool cannot do - and so is a host name."""
    state = tables(unit, state)
    arity, text = state["arity"], unit.text
    host = state.get("api") or frozenset()
    body_shadows = []
    for _, _, name_at, body_start, body_end in state["bodies"]:
        params_at = text.find("(", name_at) + 1
        params = text[params_at:paren_end(text, params_at)]
        names = {m["name"] for part in split_params(params) if (m := PARAM_DECL.match(part))}
        body_shadows.append((body_start, body_end, names))
    out, seen = [], set()
    for m in IDENT.finditer(text):
        name = m.group(0)
        counts = arity.get(name)
        if counts is None or name in state["methods"] or name in host:
            continue
        if not own_name(text, m.start(), m.end()):
            continue
        at = call_at(text, m.end())
        if at < 0:
            continue
        args = text[at:paren_end(text, at)]
        got = count_args(args, False)
        if any(lo <= n <= hi for n in (got, count_args(args, True)) for lo, hi in counts):
            continue
        scopes = [scope for scope in body_shadows if scope[0] < m.start() < scope[1]]
        if scopes and name in min(scopes, key=lambda scope: scope[1] - scope[0])[2]:
            continue
        line = unit.line_of(m.start())
        file, where = unit.at(line)
        if (file, where, name, got) in seen:
            continue
        seen.add((file, where, name, got))
        if len(counts) == 1:
            lo, hi = next(iter(counts))
            wants = f"{lo}" if lo == hi else f"{lo} to {hi}"
            what = f"{name}() expects {wants} argument(s), got {got}"
        else:
            what = f"{name}() has no overload matching {got} argument(s)"
        out.append(Finding("arity", file, where, what))
    return out


def scope_types(text):
    """name -> the types it is declared with in this scope. A name declared twice with two types (a parameter and a
    loop variable, two blocks of one function) is left ambiguous on purpose: the rules only read a name with exactly
    one type."""
    types = {}
    for m in TYPED_NAME.finditer(text):
        kind, name = m.group(1).strip(), m.group(2)
        if kind in NOT_A_TYPE or name in KEYWORDS:
            continue
        types.setdefault(name, set()).add(kind)
    return types


def further_declarations(text, start):
    """Additional declarator names with their offsets. Unlike further_names(), this is for lexical-scope events."""
    stack = []
    for token in DECL_DELIMITER.finditer(text, start):
        ch = token[0]
        if ch in OPEN:
            stack.append(ch)
        elif stack and (stack[-1] + ch) in ('()', '[]', '{}'):
            stack.pop()
        elif not stack:
            if ch in ';)}':
                break
            if ch == ',' and (decl := NEXT_DECL.match(text, token.end())):
                yield decl.group(1), decl.start(1)


def semantic_types(unit):
    """Types safe enough to distinguish `T* name` declarations from multiplication at a statement boundary."""
    out = set(NUMERIC) | {'void', 'char', 'wchar', 'string', 'wstring'}
    for line in unit.lines:
        head = line.lstrip()
        for pattern in (TYPE_DECL, USING_DECL, DELEGATE_DECL):
            if m := pattern.match(head):
                out.add(m.group(1))
    return out


def parameters_between(text, start, stop):
    """(name, offset) for one top-level parameter list, whose bounds exclude its parentheses."""
    params, out, depth, part = text[start:stop], [], 0, 0
    for i, ch in enumerate(params + ','):
        if ch in OPEN or ch == '<':
            depth += 1
        elif ch in CLOSE or ch == '>':
            depth = max(0, depth - 1)
        elif ch == ',' and depth == 0:
            piece = params[part:i]
            if m := PARAM_DECL.match(piece):
                out.append((m['name'], start + part + m.start('name')))
            part = i + 1
    return out


def parameter_declarations(text, name_at, name):
    """(name, offset) for a definition's top-level parameters."""
    start = call_at(text, name_at + len(name))
    if start < 0:
        return []
    return parameters_between(text, start, paren_end(text, start))


def loop_scope_declarations(text, start, end, types):
    """(name, declaration, scope-open, scope-close) for for/catch variables in one function body."""
    out = []
    for match in LOOP_OR_CATCH.finditer(text, start, end):
        decl = PARAM_DECL.match(text, match.end())
        if not decl or not declaration_type(decl, types):
            continue
        cond_open = text.rfind('(', match.start(), match.end())
        cond_close = matching_bracket(text, cond_open, '(', ')', end)
        if cond_close >= end:
            continue
        body_end, _ = parse_flow_statement(text, cond_close + 1, end)
        if body_end <= cond_close:
            continue
        out.append((decl['name'], decl.start('name'), match.start(), body_end))
    return out


def lambda_scope_declarations(text, start, end):
    """(name, declaration, scope-open, scope-close) for explicit lambda parameters."""
    out = []
    for match in LAMBDA_HEAD.finditer(text, start, end):
        close = paren_end(text, match.end())
        tail = LAMBDA_BODY_TAIL.match(text, close + 1).end()
        if tail >= end or text[tail] != '{':
            continue
        body_end = matching_bracket(text, tail, '{', '}', end)
        if body_end >= end:
            continue
        out.extend((name, at, match.start(), body_end + 1)
                   for name, at in parameters_between(text, match.end(), close))
    return out


def rule_scope(unit, state):
    """Lexical local scope, deliberately narrower than `undeclared`: parameters and ordinary local declarations only.
    It catches a declaration repeated in the SAME block and a bare use after the declaring block closes. A nested block
    may shadow an outer name. Leading for/catch variables are scoped; if/while condition declarations, structured
    bindings and arbitrary missing lower-case names are not inferred. Globals, host names, type names and any
    closure-struct member name suppress an out-of-scope finding."""
    state = tables(unit, state)
    text, out, types = unit.text, [], semantic_types(unit)
    globals_ = set(state['file_scope']) | set(state.get('api') or ()) | types
    members = set().union(*state['members'].values()) if state['members'] else set()
    globals_.update(members)
    # statement_declarations is a whole-bundle walk. Build it once, then bisect the slice for each body; walking the
    # Rewalking all declarations for each function would make this rule quadratic.
    locals_ = []
    for decl in statement_declarations(text):
        if not declaration_type(decl, types):
            continue
        locals_.append((decl.start('name'), decl['name']))
        locals_.extend((at, name) for name, at in further_declarations(text, decl.end()))
    locals_.sort()
    local_pos = [at for at, _ in locals_]

    for _, fn, head, start, end in state['bodies']:
        params = parameter_declarations(text, head, fn)
        lo, hi = bisect.bisect_right(local_pos, start), bisect.bisect_left(local_pos, end)
        loop_decls = loop_scope_declarations(text, start + 1, end, types)
        lambda_decls = lambda_scope_declarations(text, start + 1, end)
        scoped_decls = loop_decls + lambda_decls
        declarations = params + [(name, at) for at, name in locals_[lo:hi]] + [(n, at) for n, at, _, _ in scoped_decls]
        decl_at = {at: name for name, at in declarations if start < at < end}

        # The function body and its parameters are one scope. Every inner pair of braces is a child block; treating an
        # initializer's braces as an empty child is harmless because its declarator precedes the opener.
        events = []
        for name, at in params:
            events.append((at, 1, 'decl', name))
        for name, _, opened, closed in scoped_decls:
            events.append((opened, 0, 'open', ''))
            events.append((closed, 3, 'close', ''))
        for at, name in decl_at.items():
            events.append((at, 1, 'decl', name))
        for i in range(start + 1, end):
            if text[i] == '{':
                events.append((i, 0, 'open', ''))
            elif text[i] == '}':
                events.append((i, 0, 'close', ''))
        for ident in IDENT.finditer(text, start + 1, end):
            events.append((ident.start(), 2, 'use', ident.group(0)))
        events.sort()

        root = {}
        for name, at in params:
            root[name] = at
        scopes, expired, reported = [root], {}, set()
        for at, _, kind, name in events:
            if kind == 'open':
                scopes.append({})
                continue
            if kind == 'close':
                if len(scopes) > 1:
                    closed = scopes.pop()
                    close_file, close_line = unit.at(unit.line_of(at))
                    for old, declared in closed.items():
                        expired[old] = (declared, close_file, close_line)
                continue
            if kind == 'decl':
                # Parameters were preloaded into the root so their own event is not a redeclaration.
                if at in {p for p in scopes[-1].values()}:
                    continue
                if name in scopes[-1]:
                    file, line = unit.at(unit.line_of(at))
                    first_file, first_line = unit.at(unit.line_of(scopes[-1][name]))
                    out.append(Finding('scope', file, line,
                                       f'`{name}` is already declared in this block at {first_file}:{first_line}'))
                else:
                    scopes[-1][name] = at
                continue
            if name in KEYWORDS or name in globals_ or at in decl_at:
                continue
            if not own_name(text, at, at + len(name)) or any(name in scope for scope in reversed(scopes)):
                continue
            old = expired.get(name)
            if old is None:
                continue
            file, line = unit.at(unit.line_of(at))
            declared, close_file, close_line = old
            first_file, first_line = unit.at(unit.line_of(declared))
            key = (file, line, name)
            if key in reported:
                continue
            reported.add(key)
            out.append(Finding('scope', file, line,
                               f'`{name}` is out of scope here; it was declared at {first_file}:{first_line} and its '
                               f'block ended at {close_file}:{close_line}'))
    return out


def matching_bracket(text, at, opener, closer, limit=None):
    depth, stop = 0, len(text) if limit is None else limit
    for i in range(at, stop):
        if text[i] == opener:
            depth += 1
        elif text[i] == closer:
            depth -= 1
            if depth == 0:
                return i
    return stop


def skip_space(text, at, end):
    while at < end and text[at].isspace():
        at += 1
    return at


def word_here(text, at, word):
    return (text.startswith(word, at) and (at == 0 or not (text[at - 1].isalnum() or text[at - 1] == '_')) and
            (at + len(word) == len(text) or not (text[at + len(word)].isalnum() or text[at + len(word)] == '_')))


def statement_tail(text, at, end):
    """End of one semicolon statement, ignoring delimiters nested inside it."""
    stack = []
    pairs = {')': '(', ']': '[', '}': '{'}
    for i in range(at, end):
        ch = text[i]
        if ch in '([{':
            stack.append(ch)
        elif ch in ')]}':
            if stack and stack[-1] == pairs[ch]:
                stack.pop()
        elif ch == ';' and not stack:
            return i + 1
    return end


def parse_flow_statement(text, at, end, depth=0):
    """(next offset, falls-through): True/False/None, where None is an intentionally unknown control shape."""
    at = skip_space(text, at, end)
    if at >= end:
        return end, True
    if text[at] == '{':
        close = matching_bracket(text, at, '{', '}', end)
        return min(close + 1, end), block_fallthrough(text, at + 1, close, depth + 1)
    if word_here(text, at, 'return') or word_here(text, at, 'throw'):
        return statement_tail(text, at, end), False
    if word_here(text, at, 'defer'):
        body = skip_space(text, at + len('defer'), end)
        if body >= end or text[body] != '{':
            return end, None
        close = matching_bracket(text, body, '{', '}', end)
        return (min(close + 1, end), True) if close < end else (end, None)
    if depth >= FLOW_DEPTH_MAX:
        return end, None
    if word_here(text, at, 'if'):
        cond = skip_space(text, at + 2, end)
        if cond >= end or text[cond] != '(':
            return end, None
        close = matching_bracket(text, cond, '(', ')', end)
        nxt, yes = parse_flow_statement(text, close + 1, end, depth + 1)
        tail = skip_space(text, nxt, end)
        if not word_here(text, tail, 'else'):
            # At the recursion bound `nxt` is only a conservative stop, so it cannot prove there was no matching else.
            return nxt, None if yes is None else True
        nxt, no = parse_flow_statement(text, tail + 4, end, depth + 1)
        if yes is False and no is False:
            return nxt, False
        if yes is True or no is True:
            return nxt, True
        return nxt, None
    for keyword in ('switch', 'for', 'while'):
        if not word_here(text, at, keyword):
            continue
        cond = skip_space(text, at + len(keyword), end)
        if cond >= end or text[cond] != '(':
            return end, None
        close = matching_bracket(text, cond, '(', ')', end)
        nxt, _ = parse_flow_statement(text, close + 1, end, depth + 1)
        return nxt, None
    if word_here(text, at, 'do'):
        nxt, _ = parse_flow_statement(text, at + 2, end, depth + 1)
        return statement_tail(text, nxt, end), None
    if word_here(text, at, 'try'):
        nxt, _ = parse_flow_statement(text, at + 3, end, depth + 1)
        while True:
            tail = skip_space(text, nxt, end)
            if not word_here(text, tail, 'catch'):
                break
            cond = text.find('(', tail + 5, end)
            if cond < 0:
                return end, None
            close = matching_bracket(text, cond, '(', ')', end)
            nxt, _ = parse_flow_statement(text, close + 1, end, depth + 1)
        return nxt, None
    return statement_tail(text, at, end), True


def block_fallthrough(text, start, end, depth=0):
    """Whether the end is reachable; None means a terminal shape this small parser refuses to decide."""
    if depth >= FLOW_DEPTH_MAX:
        return None
    at, flow = start, True
    while (at := skip_space(text, at, end)) < end:
        nxt, statement = parse_flow_statement(text, at, end, depth)
        if nxt <= at:
            return None
        if statement is False:
            return False
        if statement is None:
            flow = None
        at = nxt
    return flow


def lambda_ranges(text, start, end):
    """Bodies whose returns belong to a lambda, not to the containing named function."""
    out = []
    for m in LAMBDA_HEAD.finditer(text, start, end):
        close = paren_end(text, m.end())
        tail = LAMBDA_BODY_TAIL.match(text, close + 1).end()
        if tail >= end or text[tail] != '{':
            continue
        stop = matching_bracket(text, tail, '{', '}', end)
        out.append((tail, stop))
    return out


def rule_return(unit, state):
    """Return-value consistency plus conservative fallthrough. Sequential statements and if/else are decided; a
    terminal switch, try or loop is unknown, and control nesting beyond FLOW_DEPTH_MAX fails open rather than risking
    Python recursion failure."""
    state = tables(unit, state)
    text, out = unit.text, []
    for ret, name, head, start, end in state['bodies']:
        known_return = re.fullmatch(r"[A-Za-z_]\w*(?:::\w+)*", ret or '') or (ret or '').endswith(')')
        if not ret or ret == 'auto' or not known_return:
            continue
        nested = lambda_ranges(text, start, end)
        for match in RETURN_STMT.finditer(text, start + 1, end):
            if any(a < match.start() < b for a, b in nested):
                continue
            value = match.group(1).strip()
            file, line = unit.at(unit.line_of(match.start()))
            if ret == 'void' and value:
                out.append(Finding('return', file, line, f'void function `{name}` must not return a value'))
            elif ret != 'void' and not value:
                out.append(Finding('return', file, line, f'non-void function `{name}` must return a value'))
        if ret == 'void':
            continue
        flow = block_fallthrough(text, start + 1, end)
        if flow is True:
            file, line = unit.at(unit.line_of(head))
            out.append(Finding('return', file, line,
                               f'control reaches the end of `{name}` without a `return`, and it returns a value'))
    return out


def rule_call_type(unit, state):
    """Adapter for the typed-call checker, kept separate so its parser can be tested without this driver's CLI."""
    return [Finding('call-type', file, line, message) for file, line, message in check_calls(unit, state)]


def rule_member(unit, state):
    """Find field or method access absent from an object's unambiguous declared struct type.

    Variables are scoped per function body, so equal names in separate functions do not interfere.
    """
    state = tables(unit, state)
    members, text = state["members"], unit.text
    out = []
    for _, _, head, start, end in state["bodies"]:
        scope = scope_types(text[head:end])
        for m in MEMBER_ACCESS.finditer(text, start, end):
            name, member = m.group(1), m.group(2)
            kinds = scope.get(name)
            if not kinds or len(kinds) != 1 or not own_name(text, m.start(), m.start() + len(name)):
                continue
            kind = next(iter(kinds))
            if kind not in members or member in members[kind]:
                continue
            line = unit.line_of(m.start())
            file, where = unit.at(line)
            what = (f"no method `{member}()` on type `{kind}`" if call_at(text, m.end()) > 0
                    else f"no field `{member}` on type `{kind}`")
            out.append(Finding("member", file, where, what))
    return out


def rule_type_literal(unit, state):
    """The slice of type-mismatch that needs no inference: a string LITERAL where a numeric type is declared or
    returned, and a bare number where a `std::string` is. Read off the unmasked source, and only when the whole
    initializer or return is the one literal - `int64 n = "7"[0];` is an expression, not this."""
    state = tables(unit, state)
    out = []
    for i, line in enumerate(unit.src):
        if "=" not in line:
            continue
        m = STR_INIT.match(line) or NUM_INIT.match(line)
        if not m:
            continue
        file, where = unit.at(i)
        got = "std::string" if m.group(3).startswith('"') else "int64"
        want = m.group(1)
        out.append(Finding("type-literal", file, where,
                           f"no viable conversion from `{got}` to `{want}` - `{m.group(2)}` is declared `{want}` and "
                           f"initialized from {m.group(3)[:24]}"))
    for ret, name, _, start, end in state["bodies"]:
        numeric = ret in NUMERIC
        if not numeric and ret != "std::string":
            continue
        for i in range(unit.line_of(start), unit.line_of(end) + 1):
            m = RET_STR.match(unit.src[i]) if numeric else RET_NUM.match(unit.src[i])
            if not m:
                continue
            file, where = unit.at(i)
            got, want = ("std::string", ret) if numeric else ("int64", "std::string")
            out.append(Finding("type-literal", file, where,
                               f"no viable conversion from `{got}` to `{want}` - `{name}()` returns `{want}`"))
    return out


def rule_type_order(unit, state):
    """Find a type used above its declaration in the same file.

    Types become visible only after declaration; each ``#line`` file frame is checked independently.
    """
    types = {}
    for offset, text in unit.statements():
        head = text.lstrip()
        for pattern in (TYPE_DECL, USING_DECL, DELEGATE_DECL):
            m = pattern.match(head)
            if not m:
                continue
            file, at = unit.at(unit.line_of(offset + len(text) - len(head)))
            types.setdefault((file, m.group(1)), at)
            break
    out = []
    for i, line in enumerate(unit.lines):
        if line.startswith("#"):
            continue
        file, at = unit.at(i)
        for name, _, _ in uses(line):
            declared = types.get((file, name))
            if declared is None or at >= declared:
                continue
            out.append(Finding("type-order", file, at,
                               f"`{name}` is used before its declaration - a type is visible only below where it is "
                               f"declared, so declare it above this use (declared at {file}:{declared})"))
    return out


def rule_delegate_ref(unit, state):
    """Find delegate bindings whose floating-point reference parameters may be ABI-incompatible."""
    state = tables(unit, state)
    out = []
    for offset, text in unit.statements():
        head = text.lstrip()
        if not head.startswith("delegate"):
            continue
        m = DELEGATE_DECL.match(head)
        if not m:
            continue
        at = head.index("(", m.end(1)) + 1
        bad = [t for t in param_types(head[at:paren_end(head, at)]) if t.replace("const", "") in FLOAT_REF]
        if not bad:
            continue
        file, at = unit.at(unit.line_of(offset + len(text) - len(head)))
        out.append(Finding("delegate-ref", file, at,
                           f"delegate `{m.group(1)}` takes a `{bad[0]}` parameter - a float reference reaches the "
                           f"bound function as garbage; take it by value or return it"))
    seen = set()
    for m in CAST_FN.finditer(unit.text):
        name = m.group(1)
        for types in state["sigs"].get(name, ()):
            bad = [t for t in types if t.replace("const", "") in FLOAT_REF]
            if not bad:
                continue
            line = unit.line_of(m.start())
            file, at = unit.at(line)
            if (file, at, name) in seen:
                continue
            seen.add((file, at, name))
            out.append(Finding("delegate-ref", file, at,
                               f"`{name}` is bound as a delegate here and takes a `{bad[0]}` parameter - a float "
                               f"reference reaches it as garbage; take it by value or return it"))
    return out


def rule_tuple_param(unit, state):
    """Find tuple-returning functions with parameter shapes that may be ABI-incompatible."""
    out = []
    for m in TUPLE_ANY.finditer(unit.text):
        bad = [p.strip() for p in split_params(unit.text[m.end():paren_end(unit.text, m.end())])
               if "&" in p or "string" in p]
        if not bad:
            continue
        file, at = unit.at(unit.line_of(m.start()))
        out.append(Finding("tuple-param", file, at,
                           f"`{m.group(1)}` returns a tuple and takes `{bad[0]}` - a `std::string`, `const&` or `&` "
                           f"parameter of a tuple-returning function reaches the body as garbage; return a struct"))
    return out


def rule_intrinsics(unit, state):
    return [Finding("intrinsics", file, line, message)
            for file, line, message in check_intrinsics(unit, state)]


class ApiCatalogError(RuntimeError):
    pass


def prepare_api_rules(unit, state, rules):
    """Add visible catalogued host names only to a successfully loaded inventory, once per lint state."""
    if state.get("api_catalog_ready") or not state.get("api") or not any(name in API_RULES for name in rules):
        return
    try:
        names = api_bare_names(unit)
    except (ImportError, ValueError) as error:
        raise ApiCatalogError(f"api-arity catalog is missing or invalid: {error}") from None
    state["api"].update(names)
    state["api_catalog_ready"] = True


def rule_api_arity(unit, state):
    if not state.get("api") or state.get("bundle_errors"):
        return []
    try:
        return [Finding("api-arity", file, line, message)
                for file, line, message in check_api_arity(unit, state)]
    except (ImportError, ValueError) as error:
        raise ApiCatalogError(f"api-arity catalog is missing or invalid: {error}") from None


def parse_rule_option(raw, option, default=()):
    """A validated, de-duplicated comma list. An explicit empty item is almost always a shell/variable mistake."""
    if raw is None:
        return list(default)
    parts = [part.strip() for part in raw.split(",")]
    if not parts or any(not part for part in parts):
        raise ValueError(f"{option} must name at least one rule and may not contain an empty item")
    unknown = [name for name in parts if name not in RULES]
    if unknown:
        raise ValueError(f"unknown rule(s): {' '.join(unknown)} in {option}; known: {' '.join(RULES)}")
    return list(dict.fromkeys(parts))


def result_payload(findings, rules, unit, ms, status, problems=(), skipped=()):
    """The original five success fields stay stable; status metadata makes false-green states machine-readable."""
    return {"findings": [f.as_dict() for f in findings], "rules": list(rules),
            "files": len(unit.files) if unit else 0, "lines": len(unit.lines) if unit else 0, "ms": round(ms, 1),
            "status": status, "complete": status in ("complete", "findings"),
            "problems": list(problems), "skipped_rules": list(skipped)}

def check(unit, state, rules):
    prepare_api_rules(unit, state, rules)
    rule_functions = {
        'pragma': rule_pragma,
        'cycle': rule_cycle,
        'balance': rule_balance,
        'separator': rule_separator,
        'undeclared': rule_undeclared,
        'order': rule_order,
        'const-order': rule_const_order,
        'redeclared': rule_redeclared,
        'stmt': rule_stmt,
        'arity': rule_arity,
        'member': rule_member,
        'type-literal': rule_type_literal,
        'type-order': rule_type_order,
        'delegate-ref': rule_delegate_ref,
        'tuple-param': rule_tuple_param,
        'scope': rule_scope,
        'return': rule_return,
        'call-type': rule_call_type,
        'intrinsics': rule_intrinsics,
        'api-arity': rule_api_arity,
    }
    out = []
    for name in rules:
        rule = rule_functions.get(name)
        if rule is None:
            raise ValueError(f"unknown rule: {name}")
        out.extend(rule(unit, state))
    out.sort(key=lambda finding: (finding.file, finding.line, finding.rule, finding.message))
    return out

# ---- typed local-call analysis ---------------------------------------------

_calls_NUMERIC = frozenset("bool char wchar int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64".split())
_calls_STRING = frozenset(("string", "std::string"))
_calls_LITERAL_INT = re.compile(r"[+-]?(?:0[xX][0-9A-Fa-f]+|0[bB][01]+|\d+)")
_calls_LITERAL_FLOAT = re.compile(r"[+-]?(?:(?:\d+\.\d*|\.\d+)(?:[eE][+-]?\d+)?|\d+[eE][+-]?\d+)([fF]?)")
_calls_LITERAL_STRING = re.compile(r'"(?:[^"\\]|\\.)*"', re.S)
_calls_LITERAL_CHAR = re.compile(r"'(?:[^'\\]|\\.)*'", re.S)
_calls_SIMPLE_IDENT = re.compile(r"[A-Za-z_]\w*")
_calls_CAST = re.compile(r"(?:static_cast|reinterpret_cast|const_cast|dynamic_cast)\s*<\s*([^>]+)\s*>\s*\(.*\)", re.S)
_calls_CONSTRUCT = re.compile(r"([A-Za-z_]\w*(?:::\w+)*)\s*(?:\{.*\}|\(.*\))", re.S)
_calls_USING_ALIAS = re.compile(r"^using\s+([A-Za-z_]\w*)\s*=\s*([^;]+?)\s*;?\s*$", re.S)
_calls_BRACE = re.compile(r"[{}]")
_calls_EVENT_CLOSE = 0
_calls_EVENT_OPEN = 1
_calls_EVENT_DECL = 2
_calls_EVENT_CALL = 3
_calls_VALUE_DECL = re.compile(
    r"^(?:(?:const|constexpr|static|inline|mutable)\s+)*"
    r"((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*(?:\s*<[^;{}()]*>)?\s*[*&]{0,2})\s+"
    r"([A-Za-z_]\w*)\s*(?=[=;{])",
    re.S,
)


@dataclass(frozen=True)
class _calls_Param:
    type: str
    name: str
    defaulted: bool


@dataclass(frozen=True)
class _calls_Signature:
    params: tuple

    @property
    def minimum(self):
        return sum(not p.defaulted for p in self.params)

    @property
    def maximum(self):
        return len(self.params)


@dataclass(frozen=True)
class _calls_TypeInfo:
    kind: str
    closed: bool


@dataclass(frozen=True)
class _calls_Call:
    position: int
    name: str
    overloads: tuple
    spans: tuple
    line_index: int


def _calls_normal(type_name):
    value = re.sub(r"\s+", "", type_name or "")
    while value.startswith("const"):
        value = value[5:]
    while value.endswith("&"):
        value = value[:-1]
    return value


def _calls_aliases(unit):
    aliases = {}
    for _, statement in unit.statements():
        head = statement.lstrip()
        match = _calls_USING_ALIAS.match(head)
        if not match:
            continue
        target = _calls_normal(match.group(2))
        if re.fullmatch(r"(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*(?:<[^;{}()]*>)?[*&]*", target):
            aliases[match.group(1)] = target
    return aliases


def _calls_canonical(type_name, aliases):
    value = _calls_normal(type_name)
    seen = set()
    while value in aliases and value not in seen:
        seen.add(value)
        value = _calls_normal(aliases[value])
    return value


def _calls_types(unit):
    """Locally complete type facts.  A type is closed only when its declaration
    shows no base, constructor, or conversion operator; only closed types can
    prove that an implicit user conversion does not exist."""
    out = {}
    for _, statement in unit.statements():
        head = statement.lstrip()
        delegate = DELEGATE_DECL.match(head)
        if delegate:
            out[delegate.group(1)] = _calls_TypeInfo("delegate", False)
            continue
        match = TYPE_BODY.match(head)
        if not match:
            declared = TYPE_DECL.match(head)
            if declared and head.startswith("enum"):
                out[declared.group(1)] = _calls_TypeInfo("enum", False)
            continue
        name = match.group(1)
        brace = head.find("{")
        prefix, body = head[:brace], head[brace + 1:]
        kind_match = re.match(r"(struct|class)\b", head)
        kind = kind_match.group(1) if kind_match else ""
        has_base = ":" in prefix
        constructor = re.search(rf"(?:^|[;{{}}])\s*(?:explicit\s+)?{re.escape(name)}\s*\(", body)
        conversion = re.search(r"\boperator\s+[A-Za-z_]", body)
        out[name] = _calls_TypeInfo(kind, not has_base and not constructor and not conversion)
    return out


def _calls_param(part, parsed_type):
    before = part.split("=", 1)[0].strip()
    name_match = re.search(r"([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*$", before)
    name = ""
    if (name_match and name_match.group(1) not in KEYWORDS and
            _calls_normal(before) != _calls_normal(parsed_type)):
        name = name_match.group(1)
    return _calls_Param(_calls_normal(parsed_type), name, "=" in part)


def _calls_namespace_functions(text):
    names = set()
    for match in CALL_HEAD.finditer(text):
        name = match.group(1)
        if name in KEYWORDS:
            continue
        close = paren_end(text, match.end())
        tail = BODY_TAIL.match(text, close + 1)
        if text[tail.end():tail.end() + 1] == "{":
            names.add(name)
    return names


def _calls_declarations(unit, state):
    candidates, unsafe, types = {}, set(), _calls_types(unit)
    type_names = set(types)
    methods = tables(unit, state)["methods"]
    unsafe.update(methods)
    unsafe.update(state.get("api") or ())
    unsafe.update(type_names)  # construction/casts are not free calls

    for _, statement in unit.statements():
        head = statement.lstrip()
        if head.startswith("namespace"):
            unsafe.update(_calls_namespace_functions(head))
            continue
        if head.startswith("template"):
            name, _ = head_params(head)
            if name:
                unsafe.add(name)
            continue
        name, params = head_params(head)
        if name is None:
            continue
        if "..." in params:
            unsafe.add(name)
            continue
        parts = split_params(params)
        parsed = param_types(params)
        if len(parts) != len(parsed) or any(_calls_normal(t) in ("", "auto") for t in parsed):
            unsafe.add(name)
            continue
        signature = _calls_Signature(tuple(_calls_param(part, typ) for part, typ in zip(parts, parsed)))
        overloads = candidates.setdefault(name, {})
        identity = tuple(p.type for p in signature.params)
        prior = overloads.get(identity)
        if prior is not None:
            signature = _calls_Signature(tuple(
                _calls_Param(old.type, old.name or new.name, old.defaulted or new.defaulted)
                for old, new in zip(prior.params, signature.params)
            ))
        overloads[identity] = signature

    for name in unsafe:
        candidates.pop(name, None)
    return {name: tuple(signatures.values()) for name, signatures in candidates.items()}, unsafe, types


def _calls_globals(unit):
    out = {}
    for _, statement in unit.statements():
        head = statement.lstrip()
        if head.startswith(("template", "namespace", "struct", "class", "enum", "delegate", "using")):
            continue
        name, _ = head_params(head)
        if name is not None:
            continue
        match = _calls_VALUE_DECL.match(head)
        if match:
            out.setdefault(match.group(2), set()).add(_calls_normal(match.group(1)))
    return out


def _calls_declared_kind(raw_type, indirect, aliases, known):
    """A concrete type or None. None is still a declaration: an unknown/auto
    local must shadow an outer concrete name even though it cannot type a call."""
    kind = _calls_canonical(raw_type, aliases)
    if kind == "auto" or (kind not in known and not kind.startswith("std::")):
        return None
    return kind + "*" * (indirect or "").count("*")


def _calls_local_declarations(text, aliases, known):
    """One whole-unit token walk, shared by every body.

    statement_declarations supplies token-boundary-aware matches.  Unknown
    declaration heads are retained as shadows; treating an expression-shaped
    unknown as a declaration can only suppress this conservative rule.
    """
    out = []
    for match in statement_declarations(text):
        raw_type, name = match["type"], match["name"]
        if (raw_type in NOT_A_TYPE and raw_type != "auto") or name in KEYWORDS:
            continue
        kind = _calls_declared_kind(raw_type, match["indirect"], aliases, known)
        out.append((match.start("name"), name, kind))
        out.extend((at, extra, kind) for extra, at in further_declarations(text, match.end()))
    out.sort(key=lambda item: item[0])
    return out


def _calls_parameters(text, head, start, aliases, known):
    name = IDENT.match(text, head)
    if not name:
        return {}
    open_at = call_at(text, name.end())
    if open_at < 0:
        return {}
    close_at = paren_end(text, open_at)
    if close_at >= start:
        return {}
    out = {}
    for part in split_params(text[open_at:close_at]):
        match = PARAM_DECL.match(part)
        if not match:
            continue
        out[match["name"]] = _calls_declared_kind(match["type"], match["indirect"], aliases, known)
    return out


def _calls_loop_events(text, start, end, aliases, known):
    """Synthetic scopes for for/catch heads, including braceless bodies."""
    events = []
    for match in LOOP_OR_CATCH.finditer(text, start, end):
        decl = PARAM_DECL.match(text, match.end())
        if not decl:
            continue
        cond_open = text.rfind("(", match.start(), match.end())
        cond_close = matching_bracket(text, cond_open, "(", ")", end)
        if cond_close >= end:
            continue
        body_end, _ = parse_flow_statement(text, cond_close + 1, end)
        if body_end <= cond_close:
            continue
        kind = _calls_declared_kind(decl["type"], decl["indirect"], aliases, known)
        events.append((match.start(), _calls_EVENT_OPEN, "open", "", None))
        events.append((decl.start("name"), _calls_EVENT_DECL, "decl", decl["name"], kind))
        for extra, at in further_declarations(text, decl.end()):
            if at < cond_close:
                events.append((at, _calls_EVENT_DECL, "decl", extra, kind))
        events.append((body_end, _calls_EVENT_CLOSE, "close", "", None))
    return events


def _calls_lambda_events(text, start, end, aliases, known):
    """Lambda parameters/captures begin in the lambda body scope. Captures are
    unknown on purpose: resolving init-capture expression types is out of scope."""
    events = []
    for match in LAMBDA_HEAD.finditer(text, start, end):
        close = paren_end(text, match.end())
        tail = LAMBDA_BODY_TAIL.match(text, close + 1).end()
        if tail >= end or text[tail] != "{":
            continue
        capture_end = text.find("]", match.start(), match.end())
        if capture_end >= 0:
            for name in IDENT.findall(text[match.start() + 1:capture_end]):
                if name not in KEYWORDS:
                    events.append((tail, _calls_EVENT_DECL, "decl", name, None))
        for part in split_params(text[match.end():close]):
            param = PARAM_DECL.match(part)
            if param:
                kind = _calls_declared_kind(param["type"], param["indirect"], aliases, known)
                events.append((tail, _calls_EVENT_DECL, "decl", param["name"], kind))
    return events


def _calls_directive_lines(unit):
    blocked, continued = set(), False
    for index, line in enumerate(unit.lines):
        stripped = line.lstrip()
        if continued or stripped.startswith("#"):
            blocked.add(index)
        continued = (continued or stripped.startswith("#")) and line.rstrip().endswith("\\")
    return blocked


def _calls_split_args(text, start, end):
    body = text[start:end]
    if not body.strip():
        return []
    # Angle brackets cannot be distinguished from comparison operators without
    # parsing.  Refuse the whole call instead of choosing one interpretation.
    if "<" in body or ">" in body:
        return None
    out, stack, mark = [], [], start
    pairs = {')': '(', ']': '[', '}': '{'}
    for pos in range(start, end):
        char = text[pos]
        if char in "([{":
            stack.append(char)
        elif char in ")]}":
            if not stack or stack[-1] != pairs[char]:
                return None
            stack.pop()
        elif char == "," and not stack:
            out.append((mark, pos))
            mark = pos + 1
    if stack:
        return None
    out.append((mark, end))
    return out


def _calls_strip_parens(value):
    value = value.strip()
    while value.startswith("(") and value.endswith(")"):
        depth, closes = 0, -1
        for index, char in enumerate(value):
            depth += char == "("
            depth -= char == ")"
            if depth == 0:
                closes = index
                break
        if closes != len(value) - 1:
            break
        value = value[1:-1].strip()
    return value


def _calls_infer(masked, source, local, global_types, aliases, known_types):
    value = _calls_strip_parens(source.strip())
    masked = _calls_strip_parens(masked.strip())
    if not value:
        return None
    if _calls_LITERAL_STRING.fullmatch(value):
        return "std::string"
    if _calls_LITERAL_CHAR.fullmatch(value):
        return "char"
    if value in ("true", "false"):
        return "bool"
    float_match = _calls_LITERAL_FLOAT.fullmatch(value)
    if float_match:
        return "float32" if float_match.group(1) else "float64"
    if _calls_LITERAL_INT.fullmatch(value):
        return "int64"
    cast = _calls_CAST.fullmatch(masked)
    if cast:
        return _calls_canonical(cast.group(1), aliases)
    construct = _calls_CONSTRUCT.fullmatch(masked)
    if construct and _calls_canonical(construct.group(1), aliases) in known_types:
        return _calls_canonical(construct.group(1), aliases)
    if masked.startswith("&") and _calls_SIMPLE_IDENT.fullmatch(masked[1:].strip()):
        base = _calls_lookup(masked[1:].strip(), local, global_types, aliases)
        return base + "*" if base else None
    if masked.startswith("*") and _calls_SIMPLE_IDENT.fullmatch(masked[1:].strip()):
        base = _calls_lookup(masked[1:].strip(), local, global_types, aliases)
        return base[:-1] if base and base.endswith("*") else None
    if _calls_SIMPLE_IDENT.fullmatch(masked):
        return _calls_lookup(masked, local, global_types, aliases)
    return None


def _calls_lookup(name, scopes, global_types, aliases):
    for scope in reversed(scopes):
        if name in scope:
            value = scope[name]
            return _calls_canonical(value, aliases) if value else None
    values = global_types.get(name, ())
    normalized = {_calls_canonical(value, aliases) for value in values if value}
    return next(iter(normalized)) if len(normalized) == 1 else None


def _calls_shadowed(scopes, name):
    return any(name in scope for scope in reversed(scopes))


def _calls_compatible(argument, parameter, aliases, types):
    """yes/no/unknown.  ``no`` means no local language feature can provide a
    conversion; ``unknown`` is always a reason not to diagnose."""
    argument = _calls_canonical(argument, aliases)
    parameter = _calls_canonical(parameter, aliases)
    if argument == parameter:
        return "yes"
    if "*" in argument or "*" in parameter or "[" in argument or "[" in parameter:
        return "unknown"
    if argument in _calls_NUMERIC and parameter in _calls_NUMERIC:
        return "yes"  # viability only; never rank these conversions
    if argument in _calls_STRING and parameter in _calls_STRING:
        return "yes"
    if ((argument in _calls_STRING and parameter in _calls_NUMERIC) or
            (argument in _calls_NUMERIC and parameter in _calls_STRING)):
        return "no"
    arg_info, param_info = types.get(argument), types.get(parameter)
    if arg_info and param_info:
        return "no" if arg_info.closed and param_info.closed else "unknown"
    if arg_info and arg_info.closed and (parameter in _calls_NUMERIC or parameter in _calls_STRING):
        return "no"
    if param_info and param_info.closed and (argument in _calls_NUMERIC or argument in _calls_STRING):
        return "no"
    return "unknown"


def _calls_message(name, arguments, viable, signatures):
    mismatches = []
    for signature in viable:
        bad = []
        for index, (argument, parameter) in enumerate(zip(arguments, signature.params)):
            if _calls_compatible(argument, parameter.type, signatures["aliases"], signatures["types"]) == "no":
                bad.append((index, argument, _calls_canonical(parameter.type, signatures["aliases"]), parameter.name))
        mismatches.append(bad)
    if len(viable) == 1 and len(mismatches[0]) == 1:
        index, got, want, parameter = mismatches[0][0]
        label = parameter or f"#{index + 1}"
        if got in signatures["types"] and want in signatures["types"]:
            tail = " - they are unrelated types"
        else:
            tail = ""
        return f"{name}() parameter '{label}': no conversion from `{got}` to `{want}`{tail}"
    rendered = ", ".join(f"`{kind}`" for kind in arguments)
    return (f"{name}() has no overload accepting argument types ({rendered}); "
            f"every local candidate has a provably incompatible parameter")


def check_calls(unit, state):
    """Yield ``(file, line, message)`` for provable local call mismatches.

    Ambiguity is intentionally not emitted.  The documented diagnostics only
    demonstrates ambiguous ``min``/``max`` host overloads, while host/builtin
    candidates are outside this rule.  Inventing a user-overload ambiguity from
    primitive ranking would therefore have no local Enma evidence.
    """

    candidates, _, types = _calls_declarations(unit, state)
    if not candidates:
        return
    aliases = _calls_aliases(unit)
    global_types = _calls_globals(unit)
    source = "\n".join(unit.src)
    blocked_lines = _calls_directive_lines(unit)
    template_or_namespace = []
    for offset, statement in unit.statements():
        if statement.lstrip().startswith(("template", "namespace")):
            template_or_namespace.append((offset, offset + len(statement)))

    seen = set()
    bodies = tables(unit, state)["bodies"]
    # One declaration walk for the unit, then body slices by bisection. The old
    # code rescanned every declaration for every identifier (quadratic even in a
    # body with no calls).
    known = set(types) | set(aliases) | set(_calls_NUMERIC) | set(_calls_STRING)
    declarations = _calls_local_declarations(unit.text, aliases, known)
    declaration_positions = [item[0] for item in declarations]

    for _, fn, head, start, end in bodies:
        calls = []
        for match in IDENT.finditer(unit.text, start, end):
            name = match.group(0)
            overloads = candidates.get(name)
            if not overloads or not own_name(unit.text, match.start(), match.end()):
                continue
            call_start = call_at(unit.text, match.end())
            if call_start < 0:
                continue
            line_index = unit.line_of(match.start())
            if line_index in blocked_lines or any(a <= match.start() < b for a, b in template_or_namespace):
                continue
            call_end = paren_end(unit.text, call_start)
            if call_end >= len(unit.text):
                continue
            spans = _calls_split_args(unit.text, call_start, call_end)
            if spans is None:
                continue
            arity_candidates = tuple(sig for sig in overloads if sig.minimum <= len(spans) <= sig.maximum)
            if arity_candidates:
                calls.append(_calls_Call(match.start(), name, arity_candidates, tuple(spans), line_index))
        if not calls:
            continue

        lo = bisect.bisect_right(declaration_positions, start)
        hi = bisect.bisect_left(declaration_positions, end)
        events = [(at, _calls_EVENT_DECL, "decl", name, kind) for at, name, kind in declarations[lo:hi]]
        for brace in _calls_BRACE.finditer(unit.text, start + 1, end):
            events.append((brace.start(), _calls_EVENT_OPEN if brace.group(0) == "{" else _calls_EVENT_CLOSE,
                           "open" if brace.group(0) == "{" else "close", "", None))
        events.extend(_calls_loop_events(unit.text, start + 1, end, aliases, known))
        events.extend(_calls_lambda_events(unit.text, start + 1, end, aliases, known))
        events.extend((call.position, _calls_EVENT_CALL, "call", "", call) for call in calls)
        events.sort(key=lambda item: (item[0], item[1]))

        scopes = [_calls_parameters(unit.text, head, start, aliases, known)]
        for _, _, event, name, payload in events:
            if event == "open":
                scopes.append({})
                continue
            if event == "close":
                if len(scopes) > 1:
                    scopes.pop()
                continue
            if event == "decl":
                scopes[-1][name] = payload
                continue

            call = payload
            if _calls_shadowed(scopes, call.name):
                continue
            arguments = []
            for left, right in call.spans:
                inferred = _calls_infer(unit.text[left:right], source[left:right], scopes,
                                  global_types, aliases, types)
                if inferred is None:
                    arguments = []
                    break
                arguments.append(inferred)
            if len(arguments) != len(call.spans):
                continue

            decisions = []
            for signature in call.overloads:
                relation = [_calls_compatible(argument, parameter.type, aliases, types)
                            for argument, parameter in zip(arguments, signature.params)]
                if all(item == "yes" for item in relation):
                    decisions.append("yes")
                elif any(item == "no" for item in relation):
                    decisions.append("no")
                else:
                    decisions.append("unknown")
            if any(item != "no" for item in decisions):
                continue
            key = (unit.at(call.line_index), call.name, tuple(arguments))
            if key in seen:
                continue
            seen.add(key)
            facts = {"aliases": aliases, "types": types}
            file, line = unit.at(call.line_index)
            yield file, line, _calls_message(call.name, arguments, call.overloads, facts)

# ---- evidence-bounded intrinsic analysis -----------------------------------

_intrinsics_BUILTINS = frozenset(("int32", "int64", "uint64", "float32", "float64"))
# (origin, name, left, right) -> exact confirmed compiler diagnostic.
_intrinsics_CONFIRMED = {
    ("std", "max", "float32", "float64"):
        "no matching function template for call to `std::max` - template argument deduction failed for every "
        "candidate: `T` is deduced as both `float32` and `float64`. Name the type "
        "(`std::max<float32>(...)` or `std::max<float64>(...)`) or convert one argument.",
}

_intrinsics_FLOAT = re.compile(r"[+-]?(?:(?:\d+\.\d*|\.\d+)(?:[eE][+-]?\d+)?|\d+[eE][+-]?\d+)([fF]?)")
_intrinsics_TYPE = r"(int32|int64|uint64|float32|float64)"
_intrinsics_CAST_HEAD = re.compile(r"static_cast\s*<\s*" + _intrinsics_TYPE + r"\s*>\s*\(", re.S)
_intrinsics_C_CAST_HEAD = re.compile(r"\(\s*" + _intrinsics_TYPE + r"\s*\)", re.S)
_intrinsics_CONSTRUCT_HEAD = re.compile(_intrinsics_TYPE + r"\s*\(", re.S)
_intrinsics_IDENT = re.compile(r"[A-Za-z_]\w*")
_intrinsics_CAST_ATOM = re.compile(r"[+-]?\s*(?:[A-Za-z_]\w*|0[xX][0-9A-Fa-f]+|0[bB][01]+|\d+(?:\.\d*)?(?:[eE][+-]?\d+)?[fF]?)")
_intrinsics_QUALIFIED = re.compile(r"(?<![\w:])std\s*::\s*(min|max)\s*")
_intrinsics_UNQUALIFIED = re.compile(r"(?<![\w:.>])\b(min|max)\b\s*")
_intrinsics_MACRO = re.compile(r"^\s*#\s*define\s+(min|max)\b", re.M)
_intrinsics_USING_ANY = re.compile(r"^\s*using\s+namespace\b", re.M)
_intrinsics_USING_NAME = re.compile(r"^\s*using\s+[^;\n]*::\s*(min|max)\s*;", re.M)
_intrinsics_BRACE = re.compile(r"[{}]")


def _intrinsics_lookup(name, scopes, globals_):
    for scope in reversed(scopes):
        if name in scope:
            return scope[name]
    values = globals_.get(name, ())
    concrete = {value for value in values if value in _intrinsics_BUILTINS}
    return next(iter(concrete)) if len(concrete) == 1 else None


def _intrinsics_close_paren(value, opening):
    depth = 0
    for index in range(opening, len(value)):
        if value[index] == "(":
            depth += 1
        elif value[index] == ")":
            depth -= 1
            if depth == 0:
                return index
    return -1


def _intrinsics_explicit_type(value):
    """The type of a fully consumed explicit cast/construction, or None."""
    for pattern in (_intrinsics_CAST_HEAD, _intrinsics_CONSTRUCT_HEAD):
        match = pattern.match(value)
        if match and _intrinsics_close_paren(value, match.end() - 1) == len(value) - 1:
            return match.group(1)

    match = _intrinsics_C_CAST_HEAD.match(value)
    if not match:
        return None
    operand = value[match.end():].strip()
    if _intrinsics_CAST_ATOM.fullmatch(operand):
        return match.group(1)
    if operand.startswith("(") and _intrinsics_close_paren(operand, 0) == len(operand) - 1:
        return match.group(1)
    return None


def _intrinsics_expr_type(value, scopes, globals_):
    """A concrete builtin type, or None.  Operators, calls, members, aliases,
    templates and every expression not listed here are intentionally unknown."""
    value = _calls_strip_parens(value.strip())
    if not value:
        return None
    match = _intrinsics_FLOAT.fullmatch(value)
    if match:
        return "float32" if match.group(1) else "float64"
    explicit = _intrinsics_explicit_type(value)
    if explicit:
        return explicit
    if _intrinsics_IDENT.fullmatch(value):
        return _intrinsics_lookup(value, scopes, globals_)
    return None


def _intrinsics_local_declarations(text, known):
    """Build the declaration index once without scanning through function bodies.

    A function head cannot have a same-statement comma declarator.  Asking
    further_declarations() about one walks through every later body before it can
    find a top-level terminator, making a many-function unit quadratic.
    """
    out = []
    for match in statement_declarations(text):
        raw_type, name = match["type"], match["name"]
        if (raw_type in NOT_A_TYPE and raw_type != "auto") or name in KEYWORDS:
            continue
        kind = _calls_declared_kind(raw_type, match["indirect"], {}, known)
        out.append((match.start("name"), name, kind))
        if text[match.end():match.end() + 1] != "(":
            out.extend((at, extra, kind) for extra, at in further_declarations(text, match.end()))
    out.sort(key=lambda item: item[0])
    return out


def _intrinsics_source_hazards(unit, declarations=None, bodies=None):
    """Names for which an unqualified host call is not provably the host set,
    plus std names changed by source or preprocessing.

    This is deliberately whole-unit conservative.  A declaration below or in a
    disjoint scope may suppress a finding, but can never invent one.
    """
    text = "\n".join(unit.src)
    unqualified = set(_intrinsics_MACRO.findall(text)) | set(_intrinsics_USING_NAME.findall(text))
    macros = set(_intrinsics_MACRO.findall(text))
    if _intrinsics_USING_ANY.search(text):
        unqualified.update(("min", "max"))

    for _, statement in unit.statements():
        head = statement.lstrip()
        name, _ = head_params(head)
        if name in ("min", "max"):
            unqualified.add(name)
        if head.startswith("namespace"):
            unqualified.update(_calls_namespace_functions(head) & {"min", "max"})

    # Locals, parameters, captures and callable objects can hide a host name.
    known = set(_intrinsics_BUILTINS)
    if declarations is None:
        declarations = _intrinsics_local_declarations(unit.text, known)
    for _, name, _ in declarations:
        if name in ("min", "max"):
            unqualified.add(name)
    if bodies is None:
        bodies = tables(unit, {})["bodies"]
    for _, _, head, start, _ in bodies:
        unqualified.update(set(_calls_parameters(unit.text, head, start, {}, known)) & {"min", "max"})

    std_touched = set(macros)
    for _, statement in unit.statements():
        head = statement.lstrip()
        if head.startswith("namespace std"):
            std_touched.update(_calls_namespace_functions(head) & {"min", "max"})
        if re.search(r"\bstd\s*::\s*(?:min|max)\s*\(", head.split("{", 1)[0]):
            match = re.search(r"\bstd\s*::\s*(min|max)\s*\(", head.split("{", 1)[0])
            std_touched.add(match.group(1))
    return unqualified, std_touched


def _intrinsics_calls_in(text, start, end, unit, template_ranges, blocked_lines):
    found = []
    for origin, pattern in (("std", _intrinsics_QUALIFIED), ("global", _intrinsics_UNQUALIFIED)):
        for match in pattern.finditer(text, start, end):
            name = match.group(1)
            if origin == "global" and not own_name(text, match.start(1), match.end(1)):
                continue
            open_at = call_at(text, match.end())
            if open_at < 0:
                continue                    # explicit template arguments, declarations, non-calls
            close_at = paren_end(text, open_at)
            if close_at >= end:
                continue
            line_index = unit.line_of(match.start())
            if line_index in blocked_lines or any(a <= match.start() < b for a, b in template_ranges):
                continue
            spans = _calls_split_args(text, open_at, close_at)
            if spans is None or len(spans) != 2:
                continue
            found.append((match.start(), origin, name, tuple(spans), line_index))
    return found


def _intrinsics_uncertain_body(text, name_at, start, type_ranges):
    """Methods can resolve bare identifiers to members, which this rule does not type."""
    if any(left < start < right for left, right in type_ranges):
        return True
    before = name_at
    while before and text[before - 1].isspace():
        before -= 1
    return before >= 2 and text[before - 2] == ":" and text[before - 1] == ":"


def _intrinsics_directive_lines(unit):
    blocked, continued = set(), False
    for index, line in enumerate(unit.lines):
        stripped = line.lstrip()
        if continued or stripped.startswith("#"):
            blocked.add(index)
        continued = (continued or stripped.startswith("#")) and line.rstrip().endswith("\\")
    return blocked


def check_intrinsics(unit, state):
    """Yield confirmed intrinsic/template diagnostics as ``(file, line, text)``.

    Ordinary linting is entirely offline.  ``state`` is accepted for the shared
    plugin contract but no host query or compiler contact is made.
    """

    text = unit.text
    if not _intrinsics_QUALIFIED.search(text) and not _intrinsics_UNQUALIFIED.search(text):
        return
    known = set(_intrinsics_BUILTINS)
    declarations = _intrinsics_local_declarations(text, known)
    declaration_positions = [item[0] for item in declarations]
    bodies = tables(unit, state)["bodies"]
    unqualified_hazards, std_hazards = _intrinsics_source_hazards(unit, declarations, bodies)
    globals_ = _calls_globals(unit)
    template_ranges = []
    for offset, statement in unit.statements():
        if statement.lstrip().startswith("template"):
            template_ranges.append((offset, offset + len(statement)))
    blocked_lines = _intrinsics_directive_lines(unit)

    type_ranges = []
    for offset, statement in unit.statements():
        if TYPE_BODY.match(statement.lstrip()):
            type_ranges.append((offset, offset + len(statement)))

    seen = set()
    for _, _, head, start, end in bodies:
        if _intrinsics_uncertain_body(text, head, start, type_ranges):
            continue
        candidates = _intrinsics_calls_in(text, start, end, unit, template_ranges, blocked_lines)
        if not candidates:
            continue
        lo = bisect.bisect_right(declaration_positions, start)
        hi = bisect.bisect_left(declaration_positions, end)
        events = [(at, _calls_EVENT_DECL, "decl", name, kind)
                  for at, name, kind in declarations[lo:hi]]
        for brace in _intrinsics_BRACE.finditer(text, start + 1, end):
            opening = brace.group(0) == "{"
            events.append((brace.start(), _calls_EVENT_OPEN if opening else _calls_EVENT_CLOSE,
                           "open" if opening else "close", "", None))
        events.extend(_calls_loop_events(text, start + 1, end, {}, known))
        events.extend(_calls_lambda_events(text, start + 1, end, {}, known))
        events.extend((position, _calls_EVENT_CALL, "call", "",
                       (origin, name, spans, line_index))
                      for position, origin, name, spans, line_index in candidates)
        events.sort(key=lambda event: (event[0], event[1]))

        scopes = [_calls_parameters(text, head, start, {}, known)]
        for _, _, event, name, payload in events:
            if event == "open":
                scopes.append({})
            elif event == "close":
                if len(scopes) > 1:
                    scopes.pop()
            elif event == "decl":
                scopes[-1][name] = payload if payload in _intrinsics_BUILTINS else None
            else:
                origin, callee, spans, line_index = payload
                if origin == "global" and callee in unqualified_hazards:
                    continue
                if origin == "std" and callee in std_hazards:
                    continue
                left = _intrinsics_expr_type(text[spans[0][0]:spans[0][1]], scopes, globals_)
                right = _intrinsics_expr_type(text[spans[1][0]:spans[1][1]], scopes, globals_)
                diagnostic = _intrinsics_CONFIRMED.get((origin, callee, left, right))
                if diagnostic is None:
                    continue
                file, line = unit.at(line_index)
                key = (file, line, origin, callee, left, right)
                if key in seen:
                    continue
                seen.add(key)
                yield file, line, diagnostic

# ---- catalogued API arity analysis -----------------------------------------

def _api_catalog(arities, label):
    if not isinstance(arities, dict) or not arities:
        raise ValueError(f"{label} arities must be a non-empty dict")
    out = {}
    for name, ranges in arities.items():
        if not isinstance(name, str) or not _api_CATALOG_NAME.fullmatch(name):
            raise ValueError(f"{label} has invalid callable name {name!r}")
        if not isinstance(ranges, tuple) or not ranges:
            raise ValueError(f"{label}[{name!r}] must be a non-empty tuple of ranges")
        clean = []
        for item in ranges:
            if not isinstance(item, tuple) or len(item) != 2:
                raise ValueError(f"{label}[{name!r}] has invalid range {item!r}")
            lo, hi = item
            if (isinstance(lo, bool) or not isinstance(lo, int) or lo < 0 or
                    (hi is not None and (isinstance(hi, bool) or not isinstance(hi, int) or hi < lo))):
                raise ValueError(f"{label}[{name!r}] has invalid range {item!r}")
            clean.append((lo, hi))
        out[name] = tuple(dict.fromkeys(clean))
    return out


def _api_load_arities():
    merged = {}
    catalogs = (("Enma", _ENMA_API_ARITIES), ("Perception", _PERCEPTION_API_ARITIES))
    for label, arities in catalogs:
        for name, ranges in _api_catalog(arities, label).items():
            merged[name] = tuple(dict.fromkeys(merged.get(name, ()) + ranges))
    return merged

_api_NAME = re.compile(r"[A-Za-z_]\w*")
_api_CATALOG_NAME = re.compile(r"[A-Za-z_]\w*(?:::[A-Za-z_]\w*)*")
_api_MACRO = re.compile(r"^[ \t]*#[ \t]*define[ \t]+([A-Za-z_]\w*)\b", re.M)
_api_CALL_HEAD = re.compile(r"(?<![A-Za-z0-9_])([A-Za-z_]\w*)(?![A-Za-z0-9_])(?=\s*(?:\(|<))")
_api_NAMESPACE_DEF = re.compile(r"\bnamespace\s+((?:[A-Za-z_]\w*\s*::\s*)*[A-Za-z_]\w*)\s*\{")
_api_USING_NAMESPACE = re.compile(
    r"^\s*using\s+namespace\s+((?:[A-Za-z_]\w*\s*::\s*)*[A-Za-z_]\w*)\s*;?\s*$"
)
_api_USING_NAME = re.compile(
    r"^\s*using\s+((?:[A-Za-z_]\w*\s*::\s*)+([A-Za-z_]\w*))\s*;?\s*$"
)
_api_DECLARATION_STOP = frozenset("=()+-/%!?|^~\"'")
_api_PAIRS = {")": "(", "]": "[", "}": "{"}
_api_TEMPLATE_INTEGER = re.compile(r"(?:0[xX][0-9A-Fa-f]+|\d+)[uUlL]*$")
_api_TEMPLATE_NAME = re.compile(r"[A-Za-z_]\w*(?:\s*::\s*[A-Za-z_]\w*)*$")
_api_TEMPLATE_QUALIFIERS = frozenset(("const", "volatile", "typename", "class", "struct"))
_api_TEMPLATE_BUILTINS = frozenset((
    "bool", "char", "wchar", "int8", "int16", "int32", "int64",
    "uint8", "uint16", "uint32", "uint64", "float32", "float64",
    "string", "wstring", "void", "auto",
))


def api_bare_names(unit=None):
    """Additional unqualified host names for em_lint's name inventory.

    With a unit, include catalogued names made bare by reliable file-scope imports.
    The no-argument form remains the inventory of natively bare host functions.
    """
    catalog = _api_load_arities()
    names = {name for name in catalog if "::" not in name}
    if unit is not None:
        namespaces, named = _api_global_imports(unit, catalog)
        names.update(named)
        for spelling in catalog:
            if "::" not in spelling:
                continue
            namespace, terminal = spelling.rsplit("::", 1)
            if namespace in namespaces:
                names.add(terminal)
    return frozenset(names)


def _api_own_api_name(text, start, end):
    """Whether a call head is not a member or another namespace's name.

    A preceding ``)`` is valid after a control header or C-style return cast, so
    the generic undeclared-name ownership predicate is deliberately too strict.
    """
    cursor = start - 1
    while cursor >= 0 and text[cursor] in " \t\n":
        cursor -= 1
    if cursor >= 0 and (text[cursor] in ".]>" or text[cursor - 1:cursor + 1] in ("->", "::")):
        return False
    return text[end:end + 2] != "::"


def _api_directive_line(unit, index):
    """Whether one candidate line belongs to a preprocessor directive."""
    if unit.lines[index].lstrip().startswith("#"):
        return True
    while index and unit.lines[index - 1].rstrip().endswith("\\"):
        index -= 1
        if unit.lines[index].lstrip().startswith("#"):
            return True
    return False


def _api_qualified_name(text, start, terminal):
    """Return the whitespace-normalized ``a::b::terminal`` ending at start."""
    parts, cursor = [terminal], start
    while True:
        colons = cursor
        while colons and text[colons - 1].isspace():
            colons -= 1
        if colons < 2 or text[colons - 2:colons] != "::":
            break
        end = colons - 2
        while end and text[end - 1].isspace():
            end -= 1
        begin = end
        while begin and (text[begin - 1].isalnum() or text[begin - 1] == "_"):
            begin -= 1
        if begin == end or not _api_NAME.fullmatch(text[begin:end]):
            break
        parts.append(text[begin:end])
        cursor = begin
    return "::".join(reversed(parts)), cursor


def _api_angle_end(text, opening):
    """Closing ``>`` for one angle list, or ``None`` for an uncertain shape."""
    depth = 0
    for index in range(opening, len(text)):
        char = text[index]
        if char == "<":
            depth += 1
        elif char == ">":
            depth -= 1
            if depth == 0:
                return index
            if depth < 0:
                return None
        elif char in "(){};=!?|^~\"'":
            return None
    return None


def _api_without_type_suffix(value):
    """Remove pointer/reference/constant-array suffixes from a type-shaped argument."""
    value = value.rstrip()
    while value:
        if value.endswith("]"):
            opening = value.rfind("[")
            if opening < 0 or not re.fullmatch(r"\[\s*\d*\s*\]", value[opening:]):
                return None
            value = value[:opening].rstrip()
            continue
        if value.endswith("&&"):
            value = value[:-2].rstrip()
            continue
        if value[-1] in "*&":
            value = value[:-1].rstrip()
            continue
        break
    return value


def _api_clear_template_argument(value):
    """Whether one argument is lexically a clear type or integer template index.

    An arbitrary bare identifier is deliberately not enough: ``std::clamp < limit
    > (value)`` can be comparisons.  This is shape recognition, not API type
    ranking; accepted types are builtins, conventional ``*_t`` names, or ``std::``
    types, recursively.
    """
    value = value.strip()
    if not value:
        return False
    if _api_TEMPLATE_INTEGER.fullmatch(value):
        return True
    value = _api_without_type_suffix(value)
    if not value:
        return False
    while True:
        word = _api_NAME.match(value)
        if not word or word.group(0) not in _api_TEMPLATE_QUALIFIERS:
            break
        value = value[word.end():].lstrip()
    if not value:
        return False

    nested = value.find("<")
    if nested >= 0:
        closing = _api_angle_end(value, nested)
        if closing is None or value[closing + 1:].strip():
            return False
        if not _api_clear_template_arguments(value[nested + 1:closing]):
            return False
        head = value[:nested].strip()
    else:
        head = value
    if not _api_TEMPLATE_NAME.fullmatch(head):
        return False
    parts = _api_NAME.findall(head)
    spelling, terminal = "::".join(parts), parts[-1]
    return terminal in _api_TEMPLATE_BUILTINS or terminal.endswith("_t") or spelling.startswith("std::")


def _api_clear_template_arguments(body):
    parts, start, depth = [], 0, 0
    for index, char in enumerate(body):
        if char == "<":
            depth += 1
        elif char == ">":
            depth -= 1
            if depth < 0:
                return False
        elif char == "," and depth == 0:
            parts.append(body[start:index])
            start = index + 1
    if depth:
        return False
    parts.append(body[start:])
    return all(_api_clear_template_argument(part) for part in parts)


def _api_call_open(text, name_end, spelling):
    """Opening call parenthesis after a plain or clear explicit-type head."""
    cursor = name_end
    while cursor < len(text) and text[cursor].isspace():
        cursor += 1
    if text[cursor:cursor + 1] == "(":
        return cursor
    if text[cursor:cursor + 1] != "<" or "::" not in spelling:
        return None
    closing = _api_angle_end(text, cursor)
    if closing is None or not _api_clear_template_arguments(text[cursor + 1:closing]):
        return None
    cursor = closing + 1
    while cursor < len(text) and text[cursor].isspace():
        cursor += 1
    return cursor if text[cursor:cursor + 1] == "(" else None


def _api_balanced_arguments(body):
    stack = []
    for char in body:
        if char in "([{":
            stack.append(char)
        elif char in _api_PAIRS:
            if not stack or stack[-1] != _api_PAIRS[char]:
                return False
            stack.pop()
    return not stack


def _api_argument_bounds(body):
    """A conservative interval containing every plausible argument count.

    Angle brackets are ambiguous without parsing: a comma may be in a generic or
    next to a comparison. Counting once each way bounds every selective reading,
    so a diagnostic is emitted only when the whole interval misses the catalog.
    """
    if not body.strip():
        return 0, 0
    if not _api_balanced_arguments(body):
        return None
    plain = count_args(body, False)
    angled = count_args(body, True)
    return min(plain, angled), max(plain, angled)


def _api_range_intersects(got_lo, got_hi, want_lo, want_hi):
    return max(got_lo, want_lo) <= min(got_hi, got_hi if want_hi is None else want_hi)


def _api_render_range(lo, hi):
    if hi is None:
        return f"at least {lo}"
    return str(lo) if lo == hi else f"{lo} to {hi}"


def _api_message(name, ranges, got_lo, got_hi):
    got = str(got_lo) if got_lo == got_hi else f"{got_lo} to {got_hi} possible"
    if len(ranges) == 1:
        lo, hi = ranges[0]
        return f"{name}() expects {_api_render_range(lo, hi)} argument(s), got {got}"
    expected = ", ".join(_api_render_range(lo, hi) for lo, hi in ranges)
    return f"{name}() has no API overload matching {got} argument(s); expected {expected}"


def _api_looks_like_declaration(text, line_start, name_start):
    """Whether the statement prefix can be a return type.

    This deliberately lexical classifier is a fast skip, not a declaration
    parser. In particular, ``return std::sqrt`` begins with a statement keyword,
    while ``std::string std::format`` has only type-spelling characters. Avoiding
    a nested type regex also keeps long repeated-word expressions linear.
    """
    boundary = max(line_start - 1, *(text.rfind(token, line_start, name_start) for token in ";{}"))
    prefix = text[boundary + 1:name_start].strip()
    while prefix.startswith("template"):
        word = _api_NAME.match(prefix)
        cursor = word.end() if word and word.group(0) == "template" else 0
        while cursor < len(prefix) and prefix[cursor].isspace():
            cursor += 1
        if not cursor or prefix[cursor:cursor + 1] != "<":
            break
        closing = _api_angle_end(prefix, cursor)
        if closing is None:
            break
        prefix = prefix[closing + 1:].strip()
    if not prefix or any(char in _api_DECLARATION_STOP for char in prefix):
        return False
    first = _api_NAME.match(prefix)
    if not first or first.group(0) in NOT_A_STATEMENT_HEAD:
        return False
    return all(char.isalnum() or char == "_" or char in ":<>,*&[] \t\r\n" for char in prefix)


def _api_namespace_ranges(text, catalog):
    # Pair braces only for namespaces that could shadow a catalog qualifier.
    relevant = set()
    for spelling in catalog:
        parts = spelling.split("::")[:-1]
        relevant.update(parts)
        relevant.update("::".join(parts[:index]) for index in range(1, len(parts) + 1))
    matches = []
    for match in _api_NAMESPACE_DEF.finditer(text):
        name = "::".join(_api_NAME.findall(match.group(1)))
        if name in relevant:
            matches.append((match, name))
    if not matches:
        return []
    out = []
    # Braces are paired independently; namespace counts are tiny, and this walk
    # never happens per call site.
    stack, closes = [], {}
    for index, char in enumerate(text):
        if char == "{":
            stack.append(index)
        elif char == "}" and stack:
            closes[stack.pop()] = index
    for match, name in matches:
        opening = match.end() - 1
        closing = closes.get(opening)
        if closing is not None:
            out.append((opening, closing, name))
    return out


def _api_qualified_shadows(unit, catalog, bodies):
    """Qualified user definitions that can replace a catalog namespace call."""
    if not any("::" in name for name in catalog):
        return set()
    ranges = _api_namespace_ranges(unit.text, catalog)
    if not ranges:
        return set()
    out = set()
    for _, function, head, _, _ in bodies:
        owners = [(left, namespace) for left, right, namespace in ranges if left < head < right]
        if not owners:
            continue
        owners.sort()
        qualified = "::".join([namespace for _, namespace in owners] + [function])
        if qualified in catalog:
            out.add(qualified)
        # A nested namespace may already use C++17's ``a::b`` spelling.
        suffix = owners[-1][1] + "::" + function
        if suffix in catalog:
            out.add(suffix)
    return out


def _api_global_imports(unit, catalog):
    """Catalog spellings made bare by reliable file-scope using directives.

    Scope-local directives and namespace aliases are intentionally unresolved.
    A namespace import contributes only names that namespace actually catalogs;
    it never turns an arbitrary same-named function into a host call.
    """
    namespaces, named = set(), {}
    for _, statement in unit.statements():
        line = statement.strip()
        match = _api_USING_NAMESPACE.fullmatch(line)
        if match:
            namespaces.add("::".join(_api_NAME.findall(match.group(1))))
            continue
        match = _api_USING_NAME.fullmatch(line)
        if not match:
            continue
        spelling = "::".join(_api_NAME.findall(match.group(1)))
        if spelling in catalog:
            named.setdefault(match.group(2), set()).add(spelling)
    return namespaces, named


def _api_resolve(spelling, terminal, catalog, namespaces, named, qualified_shadows):
    if "::" in spelling:
        if spelling in qualified_shadows:
            return None
        return spelling, catalog[spelling]

    candidates = []
    if terminal in catalog:
        candidates.append(terminal)
    candidates.extend(sorted(named.get(terminal, ())))
    candidates.extend(sorted(namespace + "::" + terminal for namespace in namespaces
                             if namespace + "::" + terminal in catalog))
    candidates = list(dict.fromkeys(candidates))
    if not candidates or any(name in qualified_shadows for name in candidates):
        return None
    ranges = ()
    for name in candidates:
        ranges += catalog[name]
    return terminal, tuple(dict.fromkeys(ranges))


def check_api_arity(unit, state):
    """Yield provable catalogued API arity mismatches.

    Calls are checked only when their spelling resolves uniquely to a catalog
    entry. Bare names declared anywhere by user code, macro terminal names,
    methods, unknown namespaces, declarations and malformed calls fail open.
    """

    catalog = _api_load_arities()       # intentionally raises if either catalog is absent
    if not catalog:
        return
    text = unit.text
    terminals = {spelling.rsplit("::", 1)[-1] for spelling in catalog}

    bare_shadows = state.get("known")
    if bare_shadows is None:
        bare_shadows = declared_names(unit)
    # PARAM_DECL intentionally does not parse C function-pointer declarators.
    # Their callable names are nevertheless genuine bare shadows.
    bare_shadows = set(bare_shadows)
    bare_shadows.update(re.findall(r"\(\s*\*\s*([A-Za-z_]\w*)\s*\)\s*\(", text))
    macros = set(_api_MACRO.findall(text))
    bodies = tables(unit, state)["bodies"]
    qualified_shadows = _api_qualified_shadows(unit, catalog, bodies)
    namespaces, named_imports = _api_global_imports(unit, catalog)
    body_heads = {head for _, _, head, _, _ in bodies}
    seen = set()

    for match in _api_CALL_HEAD.finditer(text):
        terminal = match.group(1)
        if terminal not in terminals:
            continue
        spelling, chain_start = _api_qualified_name(text, match.start(), terminal)
        if "::" in spelling and spelling not in catalog:
            continue                 # member or an unlisted namespace qualification
        if not _api_own_api_name(text, chain_start, match.end()):
            continue
        resolved = _api_resolve(spelling, terminal, catalog, namespaces, named_imports, qualified_shadows)
        if resolved is None or terminal in macros:
            continue
        display, ranges = resolved
        if "::" not in spelling and terminal in bare_shadows:
            continue                 # user overload, callback, local or member shadow
        line_index = unit.line_of(match.start())
        if _api_directive_line(unit, line_index) or match.start() in body_heads:
            continue
        if _api_looks_like_declaration(text, unit.starts[line_index], chain_start):
            continue
        opening = _api_call_open(text, match.end(), spelling)
        if opening is None:
            continue
        close = paren_end(text, opening + 1)
        if close == len(text):
            continue
        bounds = _api_argument_bounds(text[opening + 1:close])
        if bounds is None:
            continue
        got_lo, got_hi = bounds
        if any(_api_range_intersects(got_lo, got_hi, lo, hi) for lo, hi in ranges):
            continue
        file, line = unit.at(line_index)
        key = (file, line, display, got_lo, got_hi)
        if key in seen:
            continue
        seen.add(key)
        yield file, line, _api_message(display, ranges, got_lo, got_hi)

# ---- portable input assembly -----------------------------------------------

# Portable input assembly for the standalone linter.
_INPUT_INCLUDE_HEAD = re.compile(r"^[^\S\r\n]*#[^\S\r\n]*include(?!\w)")
_INPUT_INCLUDE = re.compile(r'^[^\S\r\n]*#[^\S\r\n]*include[^\S\r\n]+"([^"\r\n]+)"[^\S\r\n]*$')
_INPUT_PRAGMA_HEAD = re.compile(r"^[^\S\r\n]*#[^\S\r\n]*pragma[^\S\r\n]+once(?!\w)")
_INPUT_PRAGMA = re.compile(r"^[^\S\r\n]*#[^\S\r\n]*pragma[^\S\r\n]+once[^\S\r\n]*$")
_INPUT_DRIVE_PATH = re.compile(r"^[A-Za-z]:[\\/]")


def _input_error(path, line, message):
    where = f"{path}:{line}" if line else str(path)
    raise LintInputError(where, message)


def _input_path(value):
    try:
        path = Path(value)
        if not path.is_absolute():
            path = Path.cwd() / path
        return path.resolve()
    except (OSError, RuntimeError, TypeError, ValueError) as error:
        raise LintInputError(value, f"invalid path: {error}") from None


def _input_key(path):
    # normcase follows the host filesystem instead of folding case on POSIX.
    return os.path.normcase(os.path.realpath(os.fspath(path)))


def _input_name(path, root):
    try:
        name = os.path.relpath(os.fspath(path), os.fspath(root))
    except ValueError:                 # Different Windows drives cannot be relative.
        name = path.name
    name = name.replace("\\", "/")
    if not name or any(ch in name for ch in '\r\n"'):
        raise LintInputError(path, "path cannot be represented in a #line directive")
    return name


def _input_normalize(raw, source, what):
    if "\x00" in raw:
        raise LintInputError(
            source,
            f"{what} contains an embedded NUL; expected UTF-8 text (UTF-16 input is not supported)")
    return raw.replace("\r\n", "\n").replace("\r", "\n")


def _input_read(path, what):
    if not path.exists():
        raise LintInputError(path, f"{what} does not exist")
    if not path.is_file():
        raise LintInputError(path, f"{what} is not a file")
    try:
        data = path.read_bytes()
    except OSError as error:
        raise LintInputError(path, f"cannot read {what}: {error.strerror or error}") from None
    try:
        raw = data.decode("utf-8-sig")
    except UnicodeDecodeError as error:
        raise LintInputError(path, f"{what} is not valid UTF-8 at byte {error.start}: {error.reason}") from None
    return _input_normalize(raw, path, what)


def _input_spans(raw, name):
    try:
        return list(lex(raw))
    except StripError as error:
        raise LintInputError(name, str(error)) from None


def _input_is_code(spans, offset, cursor):
    while cursor < len(spans) and spans[cursor][2] <= offset:
        cursor += 1
    if cursor < len(spans):
        kind, start, stop = spans[cursor]
        if start <= offset < stop:
            return kind == "code", cursor
    return True, cursor


def _input_mask_comments(raw, spans):
    """Mask comments once while retaining newlines and every non-comment byte."""
    chars = list(raw)
    for kind, left, right in spans:
        if kind != "comment":
            continue
        for at in range(left, right):
            if chars[at] not in "\r\n":
                chars[at] = " "
    return "".join(chars)


def _input_snapshot(path, name, raw):
    """Classify one already-read source. Directives in comments and raw literals stay inert."""
    spans = _input_spans(raw, name)
    masked = _input_mask_comments(raw, spans)
    pieces, masked_pieces = raw.split("\n"), masked.split("\n")
    if raw.endswith("\n"):
        pieces.pop()
        masked_pieces.pop()
    lines, output_lines, includes, pragma_lines = [], [], {}, set()
    offset = cursor = 0
    for number, (piece, masked_piece) in enumerate(zip(pieces, masked_pieces), 1):
        content = piece[:-1] if piece.endswith("\r") else piece
        view = masked_piece[:-1] if masked_piece.endswith("\r") else masked_piece
        lines.append(content)
        output_lines.append(view)
        hash_at = len(view) - len(view.lstrip())
        if hash_at < len(view) and view[hash_at] == "#":
            code, cursor = _input_is_code(spans, offset + hash_at, cursor)
            if code:
                if _INPUT_INCLUDE_HEAD.match(view):
                    match = _INPUT_INCLUDE.fullmatch(view)
                    if match is None:
                        _input_error(name, number,
                                     'unsupported #include directive; expected exactly #include "relative/path"')
                    target = match.group(1)
                    if (Path(target).is_absolute() or _INPUT_DRIVE_PATH.match(target) or
                            target.startswith(("//", "\\\\")) or "\x00" in target):
                        _input_error(name, number, "#include path must be relative")
                    includes[number - 1] = target
                if _INPUT_PRAGMA_HEAD.match(view):
                    if _INPUT_PRAGMA.fullmatch(view) is None:
                        _input_error(name, number,
                                     "unsupported #pragma once directive; expected exactly #pragma once")
                    pragma_lines.add(number - 1)
        offset += len(piece) + 1
    return {"path": path, "key": _input_key(path) if path is not None else None,
            "name": name, "raw": raw, "lines": lines, "output_lines": output_lines,
            "includes": includes, "pragma": bool(pragma_lines),
            "pragma_lines": pragma_lines, "include_count": 0, "entry": False}


def _input_resolve(target, parent, root, name, line):
    tried = set()
    for base in (parent.parent, root):
        try:
            candidate = (base / target).resolve()
            key = _input_key(candidate)
        except (OSError, RuntimeError, TypeError, ValueError) as error:
            _input_error(name, line, f"invalid #include path {target!r}: {error}")
        if key in tried:
            continue
        tried.add(key)
        try:
            if candidate.is_file():
                return candidate
        except OSError as error:
            _input_error(name, line, f"cannot inspect #include {target!r}: {error.strerror or error}")
    _input_error(name, line, f"include does not resolve: {target}")


def _input_line(number, name):
    return f'#line {number} "{name}"\n'


def _input_closure(entry, root):
    """Flatten with an iterative DFS: each physical source is opened at most once."""
    snapshots, by_key, done, active, out = [], {}, set(), [], []

    def load(path, what):
        key = _input_key(path)
        if key in by_key:
            return by_key[key]
        name = _input_name(path, root)
        snap = _input_snapshot(path, name, _input_read(path, what))
        by_key[key] = snap
        snapshots.append(snap)
        return snap

    first = load(entry, "entry")
    first["entry"] = True
    frames = [{"source": first, "next": 0, "resume": None}]
    active.append(first["key"])
    out.append(_input_line(1, first["name"]))

    while frames:
        frame, snap = frames[-1], frames[-1]["source"]
        index = frame["next"]
        if index >= len(snap["lines"]):
            frames.pop()
            active.pop()
            done.add(snap["key"])
            if frame["resume"] is not None:
                out.append(frame["resume"])
            continue

        frame["next"] += 1
        number = index + 1
        if index not in snap["includes"]:
            out.append("\n" if index in snap["pragma_lines"] else
                       snap["output_lines"][index] + "\n")
            continue

        target = snap["includes"][index]
        path = _input_resolve(target, snap["path"], root, snap["name"], number)
        key = _input_key(path)
        if key in active:
            start = active.index(key)
            chain = [by_key[one]["name"] for one in active[start:]]
            chain.append(by_key[key]["name"])
            _input_error(snap["name"], number, "include cycle: " + " -> ".join(chain))

        child = by_key.get(key)
        if child is None:
            child = load(path, "included source")
        child["include_count"] += 1
        if key in done:
            if not child["pragma"]:
                _input_error(snap["name"], number,
                             f"{child['name']}: included more than once and has no `#pragma once`")
            out.append("\n")
            continue

        active.append(key)
        frames.append({"source": child, "next": 0,
                       "resume": _input_line(number + 1, snap["name"])})
        out.append(_input_line(1, child["name"]))

    flags = tuple((snap["name"], snap["entry"], snap["pragma"], snap["include_count"])
                  for snap in snapshots)
    return "".join(out), first["name"], flags


def _input_standalone(raw, name):
    snap = _input_snapshot(None, name, raw)
    if snap["includes"]:
        line = min(snap["includes"]) + 1
        _input_error(name, line, "standalone input contains a live #include directive")
    return ((name, True, snap["pragma"], 0),)


def _input_has_code(unit):
    for line in unit.src:
        if not line.strip() or LINE_MARK.match(line) or PRAGMA_ONCE.match(line):
            continue
        return True
    return False


def _input_unit(raw, name, source):
    try:
        unit = Unit(raw, name)
    except StripError as error:
        raise LintInputError(source, str(error)) from None
    if not _input_has_code(unit):
        raise LintInputError(f"{source}:1",
                             "source is empty (comments, #line and #pragma once do not select code to check)")
    return unit


def build(bundle=None, entry=None, root=None, text=None):
    """Return ``(Unit, state)`` for a source closure or a standalone flattened input."""
    if text is not None and bundle is not None:
        raise LintInputError("<input>", "text and bundle are mutually exclusive")
    if bundle is not None and entry is not None:
        raise LintInputError("<input>", "entry and bundle are mutually exclusive")

    errors = []
    if text is not None:
        if not isinstance(text, str):
            raise LintInputError("<text>", "text must be a string")
        raw = text[1:] if text.startswith("\ufeff") else text
        source = str(entry) if entry is not None else "<text>"
        raw = _input_normalize(raw, source, "text input")
        name = Path(source).name if source != "<text>" else source
        flags = _input_standalone(raw, name)
    elif bundle is not None:
        path = _input_path(bundle)
        raw = _input_read(path, "bundle")
        source, name = str(path), path.name
        flags = _input_standalone(raw, name)
    else:
        if entry is None:
            raise LintInputError("<input>", "entry, bundle or text is required")
        path = _input_path(entry)
        if root is None:
            root_path = path.parent
        else:
            root_path = _input_path(root)
            if not root_path.exists():
                raise LintInputError(root_path, "root does not exist")
            if not root_path.is_dir():
                raise LintInputError(root_path, "root is not a directory")
        raw, name, flags = _input_closure(path, root_path)
        source = str(path)

    unit = _input_unit(raw, name, source)
    state = {"entry": name, "source": source, "api": set(HOST_NAMES), "api_path": None,
             "bundle_errors": errors, "include_snapshot": flags}
    state["known"] = declared_names(unit)
    state["file_scope"] = file_scope(unit)
    return unit, state


def rule_pragma(unit, state):
    """Report only snapshots that were included once and lacked a real pragma."""
    out = []
    for name, is_entry, has_pragma, count in state.get("include_snapshot", ()):
        if not is_entry and count == 1 and not has_pragma:
            out.append(Finding("pragma", name, 1,
                               "no `#pragma once` - a second include of this file compiles it twice"))
    return out


def rule_cycle(unit, state):
    return [Finding("cycle", state.get("entry", "<input>"), 1, str(error))
            for error in state.get("bundle_errors", ())]

# ---- command-line interface ------------------------------------------------

_RULE_DESCRIPTIONS = {
    "pragma": "require #pragma once in included source files",
    "cycle": "report unresolved includes and include cycles",
    "balance": "find unbalanced braces, parentheses, and brackets",
    "separator": "find missing or empty separators and empty assignments",
    "undeclared": "find unknown calls, constants, and bare function references",
    "order": "find names used too early inside same-file templates",
    "const-order": "find file-scope constants initialized before their dependencies",
    "redeclared": "find duplicate file-scope declarations and definitions",
    "stmt": "find statements that are missing a terminating semicolon",
    "arity": "find free-function calls with an impossible argument count",
    "member": "find members absent from a known struct or class",
    "type-literal": "find string and numeric literals used with incompatible types",
    "type-order": "find types used above their same-file declarations",
    "delegate-ref": "find unsafe floating-point reference parameters in delegates",
    "tuple-param": "find unsafe string or reference parameters in tuple-returning functions",
    "scope": "find same-scope redeclarations and uses of expired locals",
    "return": "find incompatible returns and proven non-void fallthrough",
    "call-type": "find calls whose known argument types match no overload",
    "intrinsics": "find evidence-backed invalid intrinsic call shapes",
    "api-arity": "find host API calls with an undocumented argument count",
}

_CLOSURE_RULES = frozenset(("pragma", "cycle"))
_API_RULES = frozenset(("undeclared", "arity", "scope", "call-type", "api-arity"))
_BARE_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
_CONTROL_NAMES = {8: r"\b", 9: r"\t", 10: r"\n", 12: r"\f", 13: r"\r"}


def _safe_text(value, encoding=None):
    """Escape controls, then fit printable text to the destination encoding."""
    out = []
    for char in str(value):
        code = ord(char)
        if code in _CONTROL_NAMES:
            out.append(_CONTROL_NAMES[code])
        elif not char.isprintable():
            out.append(char.encode("unicode_escape", "backslashreplace").decode("ascii"))
        else:
            out.append(char)
    text = "".join(out)
    if encoding:
        try:
            return text.encode(encoding, "backslashreplace").decode(encoding)
        except (LookupError, UnicodeError):
            return text.encode("ascii", "backslashreplace").decode("ascii")
    return text


def _human_print(value, file=None):
    target = sys.stdout if file is None else file
    print(_safe_text(value, getattr(target, "encoding", None)), file=target)


class _CliUsageError(ValueError):
    pass


class _CliParser(argparse.ArgumentParser):
    def error(self, message):
        raise _CliUsageError(message)


def _parser():
    parser = _CliParser(
        prog=_safe_text(Path(sys.argv[0]).name, getattr(sys.stdout, "encoding", None)),
        usage="%(prog)s [OPTIONS] ENTRY.em | --bundle FILE | - | --self-test | --list-rules",
        description="Offline static checks for Perception EnmaScript source.",
        epilog="Exit status: 0 clean, 1 findings, 2 invalid or incomplete check.",
    )
    parser.add_argument("entry", nargs="?", metavar="ENTRY.em", help="entry file, or - for UTF-8 stdin")
    parser.add_argument("--bundle", metavar="FILE", help="check one already-flattened bundle")
    parser.add_argument(
        "--root",
        metavar="DIR",
        help="fallback include root after sibling lookup (disk entries only)",
    )
    parser.add_argument(
        "--allow",
        action="append",
        default=[],
        metavar="NAME",
        help="allow one additional bare host symbol; repeat as needed",
    )
    parser.add_argument("--rules", metavar="LIST", help="run only these comma-separated rules")
    parser.add_argument("--skip", metavar="LIST", help="skip these comma-separated rules")
    parser.add_argument("--quiet", action="store_true", help="print findings but no completion summary")
    parser.add_argument("--json", action="store_true", help="write one machine-readable result to stdout")
    parser.add_argument("--self-test", action="store_true", help="run built-in in-memory smoke tests and exit")
    parser.add_argument("--list-rules", action="store_true", help="list rule names and descriptions and exit")
    return parser


def _elapsed_ms(start):
    return (time.perf_counter() - start) * 1000.0


def _write_json(findings, rules, unit, ms, status, problems=(), skipped=()):
    payload = result_payload(findings, rules, unit, ms, status, problems, skipped)
    sys.stdout.write(json.dumps(payload, indent=2, ensure_ascii=True) + "\n")


def _incomplete(message, start, json_mode=False, rules=(), unit=None, skipped=()):
    if json_mode:
        _write_json([], rules, unit, _elapsed_ms(start), "incomplete", (str(message),), skipped)
    else:
        _human_print(f"error: {message}", file=sys.stderr)
    return 2


def _rule_metadata_problem():
    actual = set(RULES)
    described = set(_RULE_DESCRIPTIONS)
    missing = sorted(actual - described)
    extra = sorted(described - actual)
    parts = []
    if missing:
        parts.append("missing descriptions for " + ", ".join(missing))
    if extra:
        parts.append("descriptions for unavailable rules " + ", ".join(extra))
    return "; ".join(parts)


def _list_rules():
    problem = _rule_metadata_problem()
    if problem:
        _human_print(f"error: internal rule metadata mismatch: {problem}", file=sys.stderr)
        return 2
    width = max(len(name) for name in RULES)
    for name in RULES:
        _human_print(f"{name:<{width}}  {_RULE_DESCRIPTIONS[name]}")
    return 0


def _read_stdin():
    stream = getattr(sys.stdin, "buffer", None)
    try:
        data = stream.read() if stream is not None else sys.stdin.read()
    except OSError as error:
        reason = getattr(error, "strerror", None) or str(error)
        raise LintInputError("<stdin>", f"cannot read input: {reason}") from None
    if isinstance(data, str):
        return data
    try:
        return data.decode("utf-8-sig")
    except UnicodeDecodeError as error:
        raise LintInputError(
            "<stdin>", f"input is not valid UTF-8 at byte {error.start}: {error.reason}"
        ) from None


def _self_test():
    problem = _rule_metadata_problem()
    if problem:
        _human_print(f"not ok - internal rule metadata mismatch: {problem}", file=sys.stderr)
        return 1

    tests = (
        (
            "initializer missing comma",
            "const int32 TABLE[2][2] = {\n    {1, 2}\n    {3, 4}\n};\n",
            ("separator",),
            ("separator", None, None),
        ),
        (
            "clean map initializer",
            "const std::map<int32, int32> VALUES = {\n    {1, 10},\n    {2, 20},\n};\n",
            ("separator",),
            None,
        ),
        (
            "mapped diagnostic",
            '#line 37 "mapped_case.em"\nconst int32 VALUES[] = {1 2};\n',
            ("separator",),
            ("separator", "mapped_case.em", 37),
        ),
        (
            "host API arity",
            "void smoke() {\n    std::string name = get_username(1);\n}\n",
            ("api-arity",),
            ("api-arity", None, None),
        ),
        (
            "nested controls",
            "int32 choose(bool outer, bool inner) {\n"
            "    if (outer) {\n"
            "        while (inner) {\n"
            "            if (!outer) { break; }\n"
            "            return 1;\n"
            "        }\n"
            "    }\n"
            "    return 0;\n"
            "}\n",
            ("balance", "separator", "stmt", "scope", "return"),
            None,
        ),
    )

    failed = 0
    for index, (name, source, rules, expected) in enumerate(tests, 1):
        try:
            unit, state = build(entry=f"<self-test-{index}>", text=source)
            findings = check(unit, state, rules)
            if expected is None:
                passed = not findings
            else:
                rule, file, line = expected
                passed = any(
                    finding.rule == rule
                    and (file is None or finding.file == file)
                    and (line is None or finding.line == line)
                    for finding in findings
                )
            if passed:
                _human_print(f"ok {index} - {name}")
                continue
            failed += 1
            detail = "; ".join(str(finding) for finding in findings) or "no finding"
            _human_print(f"not ok {index} - {name}: {detail}", file=sys.stderr)
        except Exception as error:
            failed += 1
            _human_print(f"not ok {index} - {name}: {error}", file=sys.stderr)

    if failed:
        _human_print(f"self-test: {failed} of {len(tests)} failed", file=sys.stderr)
        return 1
    _human_print(f"self-test: {len(tests)} passed")
    return 0


def _mode_problem(args):
    modes = int(args.entry is not None) + int(args.bundle is not None) + int(args.self_test) + int(args.list_rules)
    if modes == 0:
        return "choose one input: ENTRY.em, --bundle FILE, -, --self-test, or --list-rules"
    if modes > 1:
        return "choose exactly one of ENTRY.em, --bundle FILE, -, --self-test, or --list-rules"
    if args.self_test or args.list_rules:
        extras = []
        if args.root is not None:
            extras.append("--root")
        if args.allow:
            extras.append("--allow")
        if args.rules is not None:
            extras.append("--rules")
        if args.skip is not None:
            extras.append("--skip")
        if args.quiet:
            extras.append("--quiet")
        if args.json:
            extras.append("--json")
        if extras:
            return f"{', '.join(extras)} may only be used for a lint input"
    return ""


def _emit_lint(args, findings, rules, unit, state, start, status, problems=(), skipped=()):
    ms = _elapsed_ms(start)
    if args.json:
        _write_json(findings, rules, unit, ms, status, problems, skipped)
        return

    for finding in findings:
        _human_print(finding)
    for problem in problems:
        _human_print(f"error: incomplete check: {problem}", file=sys.stderr)
    if problems or args.quiet:
        return

    files = len(unit.files) if unit else 0
    lines = len(unit.lines) if unit else 0
    _human_print(f"{len(findings)} finding(s) in {files} file(s), {lines} lines ({ms:.0f} ms)")
    _human_print(f"  status: {status}; rules: {' '.join(rules)}")
    if skipped:
        _human_print(f"  skipped for this input: {' '.join(skipped)}")
    allowed = len(args.allow)
    if allowed:
        _human_print(f"  additional host symbols: {allowed}")


def main(argv=None):
    start = time.perf_counter()
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    json_requested = "--json" in raw_argv
    try:
        args = _parser().parse_args(raw_argv)
    except _CliUsageError as error:
        return _incomplete(f"{error}; use --help for usage", start, json_requested)

    problem = _mode_problem(args)
    if problem:
        return _incomplete(problem, start, args.json)
    if args.self_test:
        return _self_test()
    if args.list_rules:
        return _list_rules()

    try:
        selected = parse_rule_option(args.rules, "--rules", RULES)
        dropped = parse_rule_option(args.skip, "--skip")
    except ValueError as error:
        return _incomplete(error, start, args.json)

    invalid_allow = [name for name in args.allow if not _BARE_NAME.fullmatch(name)]
    if invalid_allow:
        shown = ", ".join(repr(name) for name in invalid_allow)
        return _incomplete(
            f"--allow expects one bare ASCII symbol per option; invalid: {shown}",
            start,
            args.json,
            selected,
        )
    args.allow = list(dict.fromkeys(args.allow))

    stdin_mode = args.entry == "-"
    disk_entry = args.entry is not None and not stdin_mode
    if args.bundle == "-":
        return _incomplete(
            "--bundle - is not supported; use positional - to lint UTF-8 stdin",
            start,
            args.json,
            selected,
        )
    if args.root is not None and not disk_entry:
        return _incomplete("--root is only valid with a disk ENTRY.em", start, args.json, selected)
    if disk_entry and Path(args.entry).suffix.lower() != ".em":
        return _incomplete(
            f"entry must be an .em file: {args.entry}", start, args.json, selected
        )

    rules = [name for name in selected if name not in dropped]
    skipped = [name for name in selected if name in dropped]
    if args.bundle is not None or stdin_mode:
        unavailable = [name for name in rules if name in _CLOSURE_RULES]
        rules = [name for name in rules if name not in _CLOSURE_RULES]
        skipped.extend(unavailable)
    if not rules:
        return _incomplete(
            "no effective rules remain after --skip and input-specific filtering",
            start,
            args.json,
            rules,
            skipped=skipped,
        )

    root = None
    if args.root is not None:
        root = Path(args.root)
        try:
            if not root.exists():
                return _incomplete(f"include root does not exist: {root}", start, args.json, rules, skipped=skipped)
            if not root.is_dir():
                return _incomplete(f"include root is not a directory: {root}", start, args.json, rules, skipped=skipped)
        except OSError as error:
            reason = getattr(error, "strerror", None) or str(error)
            return _incomplete(f"cannot inspect include root {root}: {reason}", start, args.json, rules, skipped=skipped)

    unit = None
    try:
        if stdin_mode:
            unit, state = build(entry="<stdin>", text=_read_stdin())
        elif args.bundle is not None:
            unit, state = build(bundle=args.bundle)
        elif root is not None:
            entry = Path(args.entry)
            if not entry.is_absolute() and not entry.exists():
                fallback = root / entry
                if fallback.exists():
                    entry = fallback
            unit, state = build(entry=entry, root=root)
        else:
            unit, state = build(entry=args.entry)
    except (LintInputError, StripError) as error:
        return _incomplete(error, start, args.json, rules, unit, skipped)
    except RecursionError:
        return _incomplete(
            "input nesting is too deep to analyze safely", start, args.json, rules, unit, skipped
        )
    except ValueError as error:
        return _incomplete(
            f"invalid source metadata: {error}", start, args.json, rules, unit, skipped
        )
    except (OSError, UnicodeError) as error:
        path = getattr(error, "filename", None) or args.bundle or args.entry or "<stdin>"
        reason = getattr(error, "strerror", None) or str(error)
        return _incomplete(f"{path}: cannot read input: {reason}", start, args.json, rules, unit, skipped)

    problems = [str(problem) for problem in state.get("problems", ())]
    for error in state.get("bundle_errors", ()):
        source = state.get("source", args.entry or args.bundle or "<stdin>")
        problems.append(f"{source}: incomplete include closure: {error}")

    api = state.get("api")
    api_available = bool(api)
    if not hasattr(api, "update"):
        problems.append("host symbol inventory is unavailable")
    else:
        api.update(args.allow)
    need_api = [name for name in rules if name in _API_RULES]
    if need_api and not api_available:
        problems.append("host symbol inventory is empty; required by: " + " ".join(need_api))

    findings = []
    if not problems:
        try:
            findings = check(unit, state, rules)
        except (LintInputError, StripError) as error:
            problems.append(str(error))
        except RecursionError:
            problems.append("input nesting is too deep to analyze safely")
        except ValueError as error:
            problems.append(f"invalid source metadata: {error}")
        except RuntimeError as error:
            problems.append(f"cannot complete check: {error}")
        except (OSError, UnicodeError) as error:
            reason = getattr(error, "strerror", None) or str(error)
            problems.append(f"cannot complete check: {reason}")

    status = "incomplete" if problems else "findings" if findings else "complete"
    _emit_lint(args, findings, rules, unit, state, start, status, problems, skipped)
    if problems:
        return 2
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
