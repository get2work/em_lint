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
from array import array
from collections import Counter, deque
from dataclasses import dataclass
from pathlib import Path


# ---- lexical core ---------------------------------------------------------

PRAGMA_ONCE = re.compile(r"^\s*#\s*pragma\s+once\b")

RAW_PREFIXES = ("R", "LR", "uR", "UR", "u8R")
# Enma has no u, U or u8 literals: U"a" is the name U followed by a string.
LITERAL_PREFIXES = ("L", *RAW_PREFIXES)
UNSUPPORTED_PREFIXES = frozenset(("u", "U", "u8", "uR", "UR", "u8R"))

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

_LEX_START = re.compile(r"[\"'/]")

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
            # Only a quote or a slash can start a literal or a comment.
            m = _LEX_START.search(text, i + 1)
            i = m.start() if m else n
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
    'colorpicker_t',
    'contains_key',
    'copy_buffer',
    'copy_from_clipboard',
    'copy_texture',
    'copy_to_clipboard',
    'cpu_active',
    'cpu_brand',
    'cpu_create',
    'cpu_create_process',
    'cpu_t',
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
    'frame_t',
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
    'layer_t',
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
    'prot_or',
    'push_bytes',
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
    'uc_prot',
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
    'zydis_builder_t',
    'zydis_decoded_to_request',
    'zydis_disasm',
    'zydis_encode',
    'zydis_encode_absolute',
    'zydis_mnemonic_from_string',
    'zydis_mnemonic_to_string',
    'zydis_nop_fill',
    'zydis_register_from_string',
    'zydis_register_to_string',
    'zydis_req_t',
))

# ---- Enma API arities ------------------------------------------------------

_ENMA_API_ARITIES = {}
_ENMA_API_MEMBER_ARITIES = {}
_ENMA_API_RESULT_TYPES = {}


def _enma_api__add(ranges, names):
    """Register whitespace-separated exact names sharing accepted ranges."""
    for name in names.split():
        if name in _ENMA_API_ARITIES:
            raise ValueError("duplicate Enma API arity entry: " + name)
        _ENMA_API_ARITIES[name] = ranges


def _enma_api__enma_members(owners, ranges, methods):
    for owner in owners.split():
        for method in methods.split():
            key = owner + "." + method
            if key in _ENMA_API_MEMBER_ARITIES:
                raise ValueError("duplicate Enma member arity entry: " + key)
            _ENMA_API_MEMBER_ARITIES[key] = ranges


def _enma_api__enma_results(owner, names):
    for name in names.split():
        if name not in _ENMA_API_ARITIES or name in _ENMA_API_RESULT_TYPES:
            raise ValueError("unknown or duplicate Enma result entry: " + name)
        _ENMA_API_RESULT_TYPES[name] = owner


_enma_api_EXACT_0 = ((0, 0),)
_enma_api_EXACT_1 = ((1, 1),)
_enma_api_EXACT_2 = ((2, 2),)
_enma_api_EXACT_3 = ((3, 3),)

# Core > Output, Tracked heap, Raw memory, Engine builtins.
_enma_api__add(_enma_api_EXACT_0, "heap_count time_ms cpu_features")
_enma_api__add(_enma_api_EXACT_1, "print println malloc strmalloc free set_budget set_memory_budget")
_enma_api__add(_enma_api_EXACT_2, "aligned_alloc realloc assert")
_enma_api__add(_enma_api_EXACT_3, "memcpy memmove memset memcmp")

# Builtin Instructions > Atomics (named slots), varargs, bit cast, reflection.
_enma_api__add(_enma_api_EXACT_1, "__atomic_load __bit_cast __is_class")
_enma_api__add(_enma_api_EXACT_2, "__atomic_store __atomic_xchg __atomic_xadd __is_base_of")
_enma_api__add(_enma_api_EXACT_3, "__atomic_cmpxchg")
_enma_api__add(((1, 2),), "__va_arg")

# Exceptions > termination and exception_ptr free functions.
_enma_api__add(_enma_api_EXACT_0, "std::get_terminate std::terminate std::current_exception")
_enma_api__add(_enma_api_EXACT_1, "std::set_terminate std::rethrow_exception std::make_exception_ptr")

# STD Library > pair, tuple, variant, any, smart pointers, and error codes.
_enma_api__add(_enma_api_EXACT_0, "std::generic_category std::system_category std::declval")
_enma_api__add(_enma_api_EXACT_1, "std::get std::get_if std::holds_alternative std::make_from_tuple "
              "std::make_any std::any_cast std::static_pointer_cast "
              "std::dynamic_pointer_cast std::const_pointer_cast "
              "std::reinterpret_pointer_cast std::get_deleter "
              "std::make_error_code std::make_error_condition")
_enma_api__add(_enma_api_EXACT_2, "std::make_pair std::apply")
# The packs form a tuple with one element per argument, zero to ten.
_enma_api__add(((0, 10),), "std::make_tuple std::tie std::forward_as_tuple")
_enma_api__add(((0, None),), "std::make_unique std::make_shared")
# The reference documents one- and two-variant forms only: visit(f, v) and
# visit(f, v, w).  It does not publish an open runtime-argument pack.
_enma_api__add(((2, 3),), "std::visit")

# STD Library > Memory algorithms on owned objects and iterator ranges.
_enma_api__add(_enma_api_EXACT_1, "std::destroy_at")
_enma_api__add(_enma_api_EXACT_2, "std::destroy std::destroy_n std::uninitialized_default_construct "
              "std::uninitialized_default_construct_n std::uninitialized_value_construct "
              "std::uninitialized_value_construct_n")
_enma_api__add(_enma_api_EXACT_3, "std::uninitialized_copy std::uninitialized_copy_n "
              "std::uninitialized_move std::uninitialized_move_n "
              "std::uninitialized_fill std::uninitialized_fill_n")
_enma_api__add(((1, None),), "std::construct_at")

# STD Library > String algorithms.
_enma_api__add(_enma_api_EXACT_1, "std::to_upper std::to_lower std::trim std::trim_left "
              "std::trim_right std::chars")
_enma_api__add(_enma_api_EXACT_2, "std::split std::repeat std::starts_with_i std::ends_with_i")
_enma_api__add(_enma_api_EXACT_3, "std::pad_left std::pad_right")

# STD Library > Numeric limits and character classification (free functions).
_enma_api__add(_enma_api_EXACT_1, "std::isdigit std::isalpha std::isalnum std::isspace std::islower "
              "std::isupper std::isxdigit std::isblank std::iscntrl std::isprint "
              "std::isgraph std::ispunct std::tolower std::toupper")

# STD Library > Conversion and formatting.  Defaults and the two documented
# std::format overloads are represented as accepted call counts.
_enma_api__add(((1, 3),), "std::stoi std::stol std::stoll std::stoul std::stoull")
_enma_api__add(((1, 2),), "std::stof std::stod")
_enma_api__add(_enma_api_EXACT_1, "std::to_string std::to_wstring")
_enma_api__add(_enma_api_EXACT_2, "std::join")
_enma_api__add(_enma_api_EXACT_3, "std::replace_all std::replace_first")
_enma_api__add(((1, None),), "std::format")

# STD Library > Container algorithms and comparison-category predicates.
_enma_api__add(_enma_api_EXACT_1, "std::is_eq std::is_neq std::is_lt std::is_lteq std::is_gt std::is_gteq")
_enma_api__add(((1, 3),), "std::sort std::min std::max std::minmax")
_enma_api__add(((3, 4),), "std::clamp")
_enma_api__add(_enma_api_EXACT_1, "std::sum std::min_of std::max_of std::min_idx std::max_idx "
              "std::size std::begin std::end std::cbegin std::cend std::move "
              "std::forward std::as_const std::addressof std::bit_cast")
_enma_api__add(((1, 2),), "std::next std::prev std::reverse")
_enma_api__add(_enma_api_EXACT_2, "std::transform std::filter std::any_of std::all_of "
              "std::distance std::advance std::swap std::exchange")
_enma_api__add(((2, 3),), "std::find_if")
_enma_api__add(_enma_api_EXACT_3, "std::reduce std::find std::copy std::fill std::count_if")
_enma_api__add(((3, 4),), "std::accumulate std::binary_search")

# STD Library > Threads (namespace free functions only).
_enma_api__add(_enma_api_EXACT_0, "std::this_thread::get_id std::this_thread::yield")
_enma_api__add(_enma_api_EXACT_1, "std::this_thread::sleep_for std::this_thread::sleep_until")

# STD Library > Global helpers (explicitly documented at global scope).
_enma_api__add(_enma_api_EXACT_1, "int_to_str float_to_str bool_to_str char_to_str chr ord hex_decode "
              "hex_to_int base64_encode base64_decode url_encode url_decode "
              "wstring_from_str wstring_to_str wstring_from_wchar_ptr "
              "wstring_from_utf8_ptr")
# hex_encode has documented string and integer overloads, both unary.
_enma_api__add(_enma_api_EXACT_1, "hex_encode")

# Math > scalar functions.  The reference explicitly grants the std:: spelling
# only to the listed aliases; Enma-only helpers remain bare.
_enma_api__MATH_STD_1 = (
    "sin cos tan asin acos atan sinh cosh tanh asinh acosh atanh sqrt cbrt "
    "exp log log2 log10 floor ceil round abs fabs"
)
_enma_api__MATH_STD_2 = "atan2 pow hypot fmod copysign nextafter fmin fmax"
_enma_api__add(_enma_api_EXACT_1, _enma_api__MATH_STD_1)
_enma_api__add(_enma_api_EXACT_1, " ".join("std::" + name for name in _enma_api__MATH_STD_1.split()))
_enma_api__add(_enma_api_EXACT_2, _enma_api__MATH_STD_2)
_enma_api__add(_enma_api_EXACT_2, " ".join("std::" + name for name in _enma_api__MATH_STD_2.split()))
_enma_api__add(_enma_api_EXACT_3, "lerp std::lerp")
_enma_api__add(_enma_api_EXACT_1, "deg_to_rad rad_to_deg fract sign saturate ease_in ease_out "
              "ease_in_out is_nan is_inf is_finite std::isnan std::isinf "
              "std::isfinite random_seed")
_enma_api__add(_enma_api_EXACT_2, "log_base min max step rand_int random_gaussian")
_enma_api__add(_enma_api_EXACT_3, "clamp inverse_lerp smoothstep lerp_angle move_toward wrap approx_eq")
_enma_api__add(((5, 5),), "remap")
_enma_api__add(_enma_api_EXACT_0, "random_double random_bool")

# 3D Math > global quaternion and matrix factories.
_enma_api__add(_enma_api_EXACT_0, "quat_identity mat4_identity")
_enma_api__add(_enma_api_EXACT_1, "mat4_translation mat4_scale mat4_rotation_x mat4_rotation_y "
              "mat4_rotation_z mat4_from_quat")
_enma_api__add(_enma_api_EXACT_2, "quat_from_axis_angle mat4_rotation_axis")
_enma_api__add(_enma_api_EXACT_3, "quat_from_euler mat4_look_at")
_enma_api__add(((4, 4),), "mat4_perspective")
_enma_api__add(((6, 6),), "mat4_orthographic")

# SIMD addon > typed vector arithmetic, reductions, comparisons and bitwise.
_enma_api__add(_enma_api_EXACT_1, "simd_sum_f64 simd_min_reduce_f64 simd_max_reduce_f64 simd_sum_f32 "
              "simd_sum_i64 simd_movemask_i8")
_enma_api__add(_enma_api_EXACT_2, "simd_abs_f64 simd_sqrt_f64 simd_dot_f64 simd_abs_f32 simd_sqrt_f32 simd_dot_f32")
_enma_api__add(_enma_api_EXACT_3, "simd_add_f64 simd_sub_f64 simd_mul_f64 simd_div_f64 simd_min_f64 simd_max_f64 "
              "simd_scale_f64 simd_cmp_eq_f64 simd_cmp_lt_f64 "
              "simd_add_f32 simd_sub_f32 simd_mul_f32 simd_div_f32 simd_min_f32 simd_max_f32 "
              "simd_add_i64 simd_sub_i64 simd_mul_i64 simd_add_i32 simd_sub_i32 simd_mul_i32 "
              "simd_add_i16 simd_sub_i16 simd_mul_i16 simd_add_i8 simd_sub_i8 simd_cmp_eq_i8 "
              "simd_shuffle_i8 simd_and simd_or simd_xor")
_enma_api__add(((4, 4),), "simd_fma_f64")

# Builtin Instructions > CPU gates and SIMD registers. Only the common
# value operations repeat across widths; lane reads are 128-bit only.
_enma_api__add(_enma_api_EXACT_0, "__simd_has_avx __simd_has_avx2 __simd_has_avx512 __simd_has_avx512bw")


def _enma_api__enma_registers(types, ranges, suffixes):
    _enma_api__add(ranges, " ".join(t + "_" + s for t in types.split() for s in suffixes.split()))


_enma_api__enma_float_regs = "__m128 __m128d __m256 __m256d __m512 __m512d"
_enma_api__enma_int_regs = "__m128i __m256i __m512i"
_enma_api__enma_registers(_enma_api__enma_float_regs, _enma_api_EXACT_1, "set1 sqrt abs hsum")
_enma_api__enma_registers(_enma_api__enma_float_regs, _enma_api_EXACT_2, "min max")
_enma_api__enma_registers(_enma_api__enma_int_regs, _enma_api_EXACT_1, "set1 set1_epi64")
_enma_api__enma_registers(_enma_api__enma_int_regs, _enma_api_EXACT_2, "and or xor add_epi8 add_epi16 add_epi32 add_epi64 "
                "sub_epi8 sub_epi16 sub_epi32 sub_epi64 mul_epi16 mullo_epi32")
_enma_api__enma_registers("__m128 __m128i", _enma_api_EXACT_1, "lane0 lane1 lane2 lane3")
_enma_api__enma_registers("__m128d", _enma_api_EXACT_1, "lane0 lane1 movemask")
_enma_api__enma_registers("__m128d", _enma_api_EXACT_2, "cmp_eq cmp_ne cmp_lt cmp_le cmp_gt cmp_ge")
_enma_api__enma_registers("__m256d", _enma_api_EXACT_1, "min_reduce max_reduce")
_enma_api__enma_registers("__m256d", _enma_api_EXACT_2, "cmp_eq cmp_lt")
_enma_api__enma_registers("__m128i", _enma_api_EXACT_1, "set1_epi8 set1_epi16")
_enma_api__enma_registers("__m128i", _enma_api_EXACT_2, "set_epi64x lane_epi8 lane_epi16 lane_epi64")
_enma_api__enma_registers("__m128i __m256i", _enma_api_EXACT_1, "movemask_epi8")
_enma_api__enma_registers("__m128i __m256i", _enma_api_EXACT_2, "cmp_eq_epi8 shuffle_epi8")

# Bits addon > documented global bit operations.
_enma_api__add(_enma_api_EXACT_1, "popcount popcount_i32 clz clz_i32 ctz ctz_i32 bswap bswap_i32 "
              "parity parity_i32 bit_reverse bit_reverse_i32 is_pow2 next_pow2 prev_pow2")
_enma_api__add(_enma_api_EXACT_2, "rotl rotl_i32 rotr rotr_i32 set_bit clear_bit toggle_bit test_bit "
              "align_up align_down")
_enma_api__add(_enma_api_EXACT_3, "extract_bits")
_enma_api__add(((4, 4),), "insert_bits")

# JSON addon > free construction/parsing functions.
_enma_api__add(_enma_api_EXACT_0, "json_object json_array")
_enma_api__add(_enma_api_EXACT_1, "json_parse")

# Atomic and Thread addons > free functions only.
_enma_api__add(_enma_api_EXACT_0, "memory_barrier read_barrier write_barrier yield_cpu hardware_threads")
_enma_api__add(_enma_api_EXACT_1, "sleep_us usleep sleep_ms Sleep")

# Time addon > clock, calendar, ISO, local-zone, and arithmetic free functions.
_enma_api__add(_enma_api_EXACT_0, "now_us now_ms now_ns unix_seconds mono_us local_now_us uptime_ms timezone_name")
_enma_api__add(((0, 1),), "utc_offset_seconds")
_enma_api__add(_enma_api_EXACT_1, "year month day hour minute second day_of_week day_of_year is_leap "
              "iso_format iso_parse iso_format_local")
_enma_api__add(_enma_api_EXACT_2, "days_in_month add_seconds add_days diff_us diff_ms diff_s")
_enma_api__add(_enma_api_EXACT_3, "from_ymd")
_enma_api__add(((6, 6),), "from_ymdhms")

# System addon > read-only language-library queries.
_enma_api__add(_enma_api_EXACT_0, "windows_version_major windows_version_minor windows_build_number windows_ubr "
              "windows_version_string cpu_vendor cpu_brand locale_name")
_enma_api__add(_enma_api_EXACT_1, "cpu_has")

# File addon.  The page states that every entry lives in std::filesystem;
# signatures are printed unqualified only because its examples open that namespace.
_enma_api__add(_enma_api_EXACT_1, "std::filesystem::file_read std::filesystem::file_read_bytes "
              "std::filesystem::exists std::filesystem::remove "
              "std::filesystem::remove_all std::filesystem::file_size "
              "std::filesystem::last_write_time std::filesystem::is_directory "
              "std::filesystem::create_directory std::filesystem::create_directories "
              "std::filesystem::dir_list std::filesystem::dir_walk")
_enma_api__add(_enma_api_EXACT_2, "std::filesystem::file_open std::filesystem::file_write "
              "std::filesystem::file_write_bytes std::filesystem::rename "
              "std::filesystem::copy_file")

# STD Library > strings. The wide twin omits the string_view overloads.
_enma_api__enma_strings = "std::string std::wstring"
_enma_api__enma_members(_enma_api__enma_strings, _enma_api_EXACT_0, "size length max_size empty front back pop_back capacity "
              "c_str data shrink_to_fit clear begin end cbegin cend")
_enma_api__enma_members(_enma_api__enma_strings, _enma_api_EXACT_1, "at reserve swap contains starts_with ends_with push_back")
_enma_api__enma_members(_enma_api__enma_strings, ((1, 2),), "resize")
_enma_api__enma_members(_enma_api__enma_strings, ((1, 3),), "find rfind find_first_of find_last_of "
              "find_first_not_of find_last_not_of")
_enma_api__enma_members(_enma_api__enma_strings, ((0, 2),), "erase substr")
_enma_api__enma_members(_enma_api__enma_strings, ((3, 5),), "replace")
_enma_api__enma_members(_enma_api__enma_strings, ((1, 1), (3, 5)), "compare")
_enma_api__enma_members("std::string", ((1, 3),), "append")
_enma_api__enma_members("std::string", ((1, 3),), "assign")
_enma_api__enma_members("std::string", ((2, 4),), "insert")
_enma_api__enma_members("std::wstring", ((1, 3),), "append")
_enma_api__enma_members("std::wstring", ((2, 4),), "insert")

_enma_api__enma_members("std::string_view", _enma_api_EXACT_0, "size length empty data begin end front back")
_enma_api__enma_members("std::string_view", _enma_api_EXACT_1, "at remove_prefix remove_suffix swap starts_with ends_with contains")
_enma_api__enma_members("std::string_view", ((0, 2),), "substr")
_enma_api__enma_members("std::string_view", ((2, 3),), "copy")
_enma_api__enma_members("std::string_view", ((1, 3),), "find rfind")
_enma_api__enma_members("std::string_view", ((1, 2),), "find_first_of find_last_of find_first_not_of find_last_not_of")
# The view lists (other) and (pos, n, other[, pos2[, n2]]) as distinct forms.
_enma_api__enma_members("std::string_view", ((1, 1), (3, 5)), "compare")

# STD Library > sequences and adaptors. Only positional emplace needs a prefix.
_enma_api__enma_seq = "std::vector std::deque std::list"
_enma_api__enma_members(_enma_api__enma_seq + " std::array", _enma_api_EXACT_0, "size empty front back begin end cbegin cend")
_enma_api__enma_members(_enma_api__enma_seq + " std::array", _enma_api_EXACT_1, "swap")
_enma_api__enma_members("std::array std::vector std::deque", _enma_api_EXACT_0, "max_size")
_enma_api__enma_members("std::array std::vector std::deque", _enma_api_EXACT_1, "at")
_enma_api__enma_members("std::array std::vector", _enma_api_EXACT_0, "data")
_enma_api__enma_members("std::array", _enma_api_EXACT_1, "fill")
_enma_api__enma_members(_enma_api__enma_seq, _enma_api_EXACT_0, "pop_back clear")
_enma_api__enma_members(_enma_api__enma_seq, _enma_api_EXACT_1, "push_back")
_enma_api__enma_members(_enma_api__enma_seq, ((1, 2),), "assign")
_enma_api__enma_members(_enma_api__enma_seq, ((0, None),), "emplace_back")
_enma_api__enma_members(_enma_api__enma_seq, ((1, None),), "emplace")
_enma_api__enma_members("std::vector std::deque", ((1, 2),), "resize")
_enma_api__enma_members("std::vector", _enma_api_EXACT_0, "capacity shrink_to_fit")
_enma_api__enma_members("std::vector", _enma_api_EXACT_1, "reserve")
_enma_api__enma_members("std::vector", ((2, 3),), "insert")
_enma_api__enma_members("std::vector", ((1, 2),), "erase")
_enma_api__enma_members("std::deque std::list", _enma_api_EXACT_0, "pop_front")
_enma_api__enma_members("std::deque std::list", _enma_api_EXACT_1, "push_front")
_enma_api__enma_members("std::deque std::list", ((0, None),), "emplace_front")
_enma_api__enma_members("std::deque std::list", ((2, 3),), "insert")
_enma_api__enma_members("std::list", _enma_api_EXACT_0, "reverse")
_enma_api__enma_members("std::list", ((1, 2),), "erase")
_enma_api__enma_members("std::list", ((2, 4),), "splice")
_enma_api__enma_members("std::stack std::queue", _enma_api_EXACT_0, "size empty pop")
_enma_api__enma_members("std::stack std::queue", _enma_api_EXACT_1, "push")
_enma_api__enma_members("std::stack std::queue", ((0, None),), "emplace")
_enma_api__enma_members("std::stack", _enma_api_EXACT_0, "top")
_enma_api__enma_members("std::queue", _enma_api_EXACT_0, "front back")
_enma_api__enma_members("std::initializer_list", _enma_api_EXACT_0, "begin end size")

# STD Library > maps and sets. Bounds are listed for map only.
_enma_api__enma_maps = "std::map std::unordered_map"
_enma_api__enma_assoc = _enma_api__enma_maps + " std::set std::unordered_set"
_enma_api__enma_members(_enma_api__enma_assoc, _enma_api_EXACT_0, "size empty clear begin end cbegin cend")
_enma_api__enma_members(_enma_api__enma_assoc, _enma_api_EXACT_1, "swap contains count find")
_enma_api__enma_members(_enma_api__enma_assoc, ((1, 2),), "insert erase")
_enma_api__enma_members(_enma_api__enma_assoc, ((0, None),), "emplace")
_enma_api__enma_members(_enma_api__enma_assoc, ((1, None),), "emplace_hint")
_enma_api__enma_members(_enma_api__enma_maps, _enma_api_EXACT_1, "at")
_enma_api__enma_members(_enma_api__enma_maps, ((1, None),), "try_emplace")
_enma_api__enma_members(_enma_api__enma_maps, ((2, 3),), "insert_or_assign")
_enma_api__enma_members("std::map", _enma_api_EXACT_1, "lower_bound upper_bound")
_enma_api__enma_members("std::unordered_map std::unordered_set", _enma_api_EXACT_0, "bucket_count")
_enma_api__enma_members("std::unordered_map std::unordered_set", _enma_api_EXACT_1, "reserve")

# STD Library > tuple, variant, any, optional and smart pointers.
_enma_api__enma_members("std::tuple std::variant std::any std::optional", _enma_api_EXACT_1, "swap")
_enma_api__enma_members("std::variant", _enma_api_EXACT_0, "index valueless_by_exception")
_enma_api__enma_members("std::variant std::optional", ((0, None),), "emplace")
_enma_api__enma_members("std::any std::optional", _enma_api_EXACT_0, "has_value reset")
_enma_api__enma_members("std::any", _enma_api_EXACT_0, "type")
_enma_api__enma_members("std::any", _enma_api_EXACT_1, "emplace")
_enma_api__enma_members("std::optional", _enma_api_EXACT_0, "value")
_enma_api__enma_members("std::optional", _enma_api_EXACT_1, "value_or")
_enma_api__enma_members("std::unique_ptr std::shared_ptr std::weak_ptr", _enma_api_EXACT_1, "swap")
_enma_api__enma_members("std::unique_ptr", _enma_api_EXACT_0, "get release get_deleter")
_enma_api__enma_members("std::unique_ptr", ((0, 1),), "reset")
_enma_api__enma_members("std::shared_ptr", _enma_api_EXACT_0, "get")
_enma_api__enma_members("std::shared_ptr", ((0, 2),), "reset")
_enma_api__enma_members("std::shared_ptr std::weak_ptr", _enma_api_EXACT_0, "use_count")
_enma_api__enma_members("std::shared_ptr std::weak_ptr", _enma_api_EXACT_1, "owner_before")
_enma_api__enma_members("std::weak_ptr", _enma_api_EXACT_0, "expired lock reset")
_enma_api__enma_members("std::enable_shared_from_this", _enma_api_EXACT_0, "shared_from_this weak_from_this")

# Exceptions > virtual what(); STD Library > error codes and system_error.
_enma_api__enma_members("std::exception std::bad_alloc std::bad_array_new_length std::bad_optional_access "
              "std::bad_cast std::bad_any_cast std::bad_exception std::bad_weak_ptr "
              "std::logic_error std::length_error std::out_of_range std::domain_error "
              "std::invalid_argument std::runtime_error std::range_error std::overflow_error "
              "std::underflow_error std::format_error std::system_error", _enma_api_EXACT_0, "what")
_enma_api__enma_members("std::system_error", _enma_api_EXACT_0, "code")
_enma_api__enma_members("std::error_code std::error_condition", _enma_api_EXACT_0,
              "value category message clear")
_enma_api__enma_members("std::error_code", _enma_api_EXACT_0, "default_error_condition")
_enma_api__enma_members("std::error_code std::error_condition", _enma_api_EXACT_2, "assign")

# STD Library > Threads, stop tokens; Thread and Atomic addons.
_enma_api__enma_members("std::thread std::jthread", _enma_api_EXACT_0, "joinable join detach get_id")
_enma_api__enma_members("std::thread std::jthread", _enma_api_EXACT_1, "swap")
_enma_api__enma_members("std::thread", _enma_api_EXACT_0, "hardware_concurrency")
_enma_api__enma_members("std::jthread", _enma_api_EXACT_0, "request_stop get_stop_source get_stop_token")
_enma_api__enma_members("std::stop_source", _enma_api_EXACT_0, "get_token request_stop")
_enma_api__enma_members("std::stop_source std::stop_token", _enma_api_EXACT_0, "stop_requested stop_possible")
_enma_api__enma_members("mutex spinlock", _enma_api_EXACT_0, "lock unlock try_lock")
_enma_api__enma_members("mutex", _enma_api_EXACT_0, "lock_shared unlock_shared try_lock_shared")
_enma_api__enma_members("cond_var", _enma_api_EXACT_0, "notify_one notify_all")
_enma_api__enma_members("cond_var", _enma_api_EXACT_1, "wait")
_enma_api__enma_members("atomic_int32 atomic_int64", _enma_api_EXACT_0, "load inc dec")
_enma_api__enma_members("atomic_int32 atomic_int64", _enma_api_EXACT_1, "store exchange add sub bit_and bit_or bit_xor")
_enma_api__enma_members("atomic_int32 atomic_int64", _enma_api_EXACT_2, "compare_exchange")

# 3D Math > Vector methods, quat and mat4. Components are fields, not calls.
_enma_api__enma_members("vec2 vec3 vec4 quat mat4", _enma_api_EXACT_0, "neg")
_enma_api__enma_members("vec2 vec3 vec4 quat mat4", _enma_api_EXACT_1, "add sub scale")
_enma_api__enma_members("vec2 vec3 vec4 quat", _enma_api_EXACT_0, "length length_sq normalize")
_enma_api__enma_members("vec2 vec3 vec4 quat", _enma_api_EXACT_1, "dot")
_enma_api__enma_members("vec2 vec3 vec4", _enma_api_EXACT_1, "distance")
_enma_api__enma_members("vec2 vec3 vec4", _enma_api_EXACT_2, "lerp")
_enma_api__enma_members("vec2", _enma_api_EXACT_1, "rotate")
_enma_api__enma_members("vec3", _enma_api_EXACT_1, "cross reflect project angle")
_enma_api__enma_members("vec3", _enma_api_EXACT_2, "rotate_around")
_enma_api__enma_members("quat mat4", _enma_api_EXACT_0, "inverse")
_enma_api__enma_members("quat mat4", _enma_api_EXACT_1, "mul")
_enma_api__enma_members("quat", _enma_api_EXACT_0, "conjugate to_euler")
_enma_api__enma_members("quat", _enma_api_EXACT_1, "rotate")
_enma_api__enma_members("quat", _enma_api_EXACT_2, "slerp")
_enma_api__enma_members("mat4", _enma_api_EXACT_0, "transpose determinant")
_enma_api__enma_members("mat4", _enma_api_EXACT_1, "transform_point transform_vec3 transform_vec4")
_enma_api__enma_members("mat4", _enma_api_EXACT_2, "get")
_enma_api__enma_members("mat4", _enma_api_EXACT_3, "set")

# JSON > queries, navigation, mutation and output; Regex > Methods.
_enma_api__enma_members("json_value", _enma_api_EXACT_0, "is_valid is_null is_bool is_num is_str is_array is_obj kind_id "
              "as_bool as_num as_int as_str size keys stringify pretty")
_enma_api__enma_members("json_value", _enma_api_EXACT_1, "has_key get_key get_at remove_key push_value")
_enma_api__enma_members("json_value", _enma_api_EXACT_2, "set_key")
_enma_api__enma_members("regex", _enma_api_EXACT_1, "matches has_match first find_all split groups")
_enma_api__enma_members("regex", _enma_api_EXACT_2, "replace")

# File > Streams. The namespace applies to file_t too.
_enma_api__enma_members("std::filesystem::file_t", _enma_api_EXACT_0, "is_open is_eof read_all read_line size tell flush close")
_enma_api__enma_members("std::filesystem::file_t", _enma_api_EXACT_1, "write seek")

# Free results with one documented receiver family across all overloads.
# Narrow/wide pairs like trim and join have no single string owner.
_enma_api__enma_results("std::string", "std::format std::to_string int_to_str float_to_str bool_to_str char_to_str "
              "chr hex_encode hex_decode base64_encode base64_decode url_encode url_decode wstring_to_str "
              "iso_format iso_format_local timezone_name windows_version_string cpu_vendor cpu_brand "
              "locale_name std::filesystem::file_read")
_enma_api__enma_results("std::wstring", "std::to_wstring wstring_from_str")
_enma_api__enma_results("std::vector", "std::split std::chars std::filter std::transform std::filesystem::dir_list "
              "std::filesystem::dir_walk std::filesystem::file_read_bytes")
_enma_api__enma_results("std::filesystem::file_t", "std::filesystem::file_open")
_enma_api__enma_results("std::any", "std::make_any")
_enma_api__enma_results("std::tuple", "std::make_tuple std::forward_as_tuple std::tie")
_enma_api__enma_results("std::unique_ptr", "std::make_unique")
_enma_api__enma_results("std::shared_ptr", "std::make_shared std::static_pointer_cast std::dynamic_pointer_cast "
              "std::const_pointer_cast std::reinterpret_pointer_cast")
_enma_api__enma_results("std::error_code", "std::make_error_code")
_enma_api__enma_results("std::error_condition", "std::make_error_condition")
_enma_api__enma_results("json_value", "json_parse json_object json_array")
_enma_api__enma_results("quat", "quat_identity quat_from_euler quat_from_axis_angle")
_enma_api__enma_results("mat4", "mat4_identity mat4_translation mat4_scale mat4_rotation_x mat4_rotation_y "
              "mat4_rotation_z mat4_rotation_axis mat4_from_quat mat4_perspective "
              "mat4_orthographic mat4_look_at")

# Keep only the public contract and avoid leaking grouping conveniences into
# wildcard imports used by small offline tools.

# ---- Perception API arities ------------------------------------------------

_PERCEPTION_API_ARITIES = {}
_PERCEPTION_API_MEMBER_ARITIES = {}
_PERCEPTION_API_RESULT_TYPES = {}


def _perception_api__add(names, *ranges, result=None):
    for name in names.split():
        if name in _PERCEPTION_API_ARITIES:
            raise ValueError("duplicate Perception API callable: " + name)
        _PERCEPTION_API_ARITIES[name] = ranges
        if result is not None:
            _PERCEPTION_API_RESULT_TYPES[name] = result


def _perception_api__members(receivers, methods, *counts):
    for receiver in receivers.split():
        for method in methods.split():
            key = receiver + "." + method
            if key in _PERCEPTION_API_MEMBER_ARITIES:
                raise ValueError("duplicate Perception API method: " + key)
            _PERCEPTION_API_MEMBER_ARITIES[key] = tuple((count, count) for count in counts)


# Routines, console output and host information.
_perception_api__add("register_routine", (2, 2))
_perception_api__add("unregister_routine", (1, 1))
_perception_api__add("print println print_console", (1, 1))
_perception_api__add("get_username", (0, 0))

# Existing UI input queries and per-key state.
_perception_api__add("""get_mouse_pos get_mouse_pos_desktop get_mouse_delta
     get_mouse_delta_desktop mouse_movement_received get_scroll_delta
     scrolled_up scrolled_down""", (0, 0))
_perception_api__add("is_hovered", (2, 2))
_perception_api__add("key_down key_raw_down key_fired key_toggle key_singlepress key_prev_down", (1, 1))
_perception_api__add("get_key_state", (1, 1), result="key_state_t")
_perception_api__add("get_key_name", (1, 1))
_perception_api__add("get_keys_down get_recent_key_input", (0, 0))
_perception_api__add("shift_down ctrl_down alt_down keys_down_count any_key_down", (0, 0))
_perception_api__add("key_combo contains_key", (2, 2))

_perception_api__members("key_state_t", "raw_down down fired toggle singlepress prev_down pressed_edge released_edge", 0)

# Window geometry and focus queries for a known handle.
_perception_api__add("get_window_width get_window_height get_window_pos get_window_size", (1, 1))
_perception_api__add("is_foreground_window is_window_active", (1, 1))

# CPU, timing and calendar helpers.
_perception_api__add("""cpu_vendor cpu_brand rdtsc perf_time perf_frequency get_tickcount64
     now_millisecond""", (0, 0))
_perception_api__add("day_name month_name hour12 ampm", (1, 1))

# Colors and 2D drawing. The color type itself is global.
_perception_api__add("color", (0, 0), (4, 4), result="color")
_perception_api__members("color", "with_alpha scale_rgb", 1)
_perception_api__members("color", "lerp", 2)
_perception_api__add("render::get_last_render_error", (0, 0))
_perception_api__add("render::draw_rect render::draw_rect_corners", (6, 6))
_perception_api__add("render::draw_rect_filled render::draw_rect_filled_corners", (5, 5))
_perception_api__add("render::draw_rect_outline_lines render::draw_line", (4, 4))
_perception_api__add("render::draw_circle", (5, 5))
_perception_api__add("render::draw_arc render::draw_four_corner_gradient", (7, 7))
_perception_api__add("render::draw_triangle", (6, 6))
_perception_api__add("render::draw_gradient_line", (4, 4))
_perception_api__add("render::draw_gradient_rect", (5, 5))
_perception_api__add("render::draw_polygon", (4, 5))
_perception_api__add("render::create_bitmap", (1, 2))
_perception_api__add("render::draw_bitmap", (5, 5))
_perception_api__add("render::draw_rects", (5, 7))
_perception_api__add("render::draw_rects_filled", (4, 6))
_perception_api__add("render::draw_lines", (3, 5))
_perception_api__add("render::draw_circles", (4, 6))
_perception_api__add("render::draw_sprite", (9, 10), (13, 13))
_perception_api__add("render::draw_texture", (5, 5), (8, 8), (10, 10))
_perception_api__add("render::set_2d_target", (1, 1))
_perception_api__add("render::reset_2d_target", (0, 0))

# Text, fonts, clipping and viewport.
_perception_api__add("render::draw_text", (7, 8))
_perception_api__add("render::get_text_size", (2, 5))
_perception_api__add("render::get_text_width render::get_text_height", (2, 2), (4, 4))
_perception_api__add("render::get_char_advance", (2, 2))
_perception_api__add("render::get_max_text_length", (3, 3))
_perception_api__add("render::create_font", (5, 5))
_perception_api__add("render::create_font_mem", (6, 7))
_perception_api__add("render::get_font18 render::get_font20 render::get_font24 render::get_font28", (0, 0))
_perception_api__add("render::clip_push", (2, 2))
_perception_api__add("render::clip_pop", (0, 0))
_perception_api__add("""render::get_view_size render::get_view_width render::get_view_height
     render::get_view_scale""", (0, 0))

# Shader and geometry resources. Pointer overloads add one count per
# data array together; there are no documented mixed vector/pointer forms.
_perception_api__add("render::create_shader", (3, 3))
_perception_api__add("render::create_shader_ex", (4, 4))
_perception_api__add("render::create_shader_from_bytecode", (3, 3), (5, 5))
_perception_api__add("render::create_compute_shader render::destroy_shader render::destroy_compute_shader", (1, 1))
_perception_api__add("render::get_last_shader_error render::clear_shader_includes", (0, 0))
_perception_api__add("render::set_shader_include", (2, 2))
_perception_api__add("render::create_vertex_buffer render::create_index_buffer", (3, 3))
_perception_api__add("render::create_constant_buffer", (1, 1))
_perception_api__add("render::create_structured_buffer", (4, 4))
_perception_api__add("""render::destroy_vertex_buffer render::destroy_index_buffer
     render::destroy_constant_buffer render::destroy_structured_buffer""", (1, 1))
_perception_api__add("render::update_vertex_buffer render::update_index_buffer", (3, 4))
_perception_api__add("render::bind_vertex_buffers render::buffer_cpu_size", (2, 2))
_perception_api__add("render::update_buffer_range", (4, 4))
_perception_api__add("render::copy_buffer", (7, 7))

# Meshes.
_perception_api__add("render::create_mesh_raw", (6, 6), (8, 8))
_perception_api__add("render::load_mesh_mem", (1, 2))
_perception_api__add("""render::load_mesh render::destroy_mesh render::get_mesh_vert_count
     render::get_mesh_index_count render::get_mesh_stride render::get_mesh_bounds_min
     render::get_mesh_bounds_max render::get_mesh_bounds_size render::get_mesh_bounds_center
     render::get_mesh_bounds_min_x render::get_mesh_bounds_min_y render::get_mesh_bounds_min_z
     render::get_mesh_bounds_max_x render::get_mesh_bounds_max_y render::get_mesh_bounds_max_z""", (1, 1))

# Pipeline state. Optional handles still occupy argument slots.
_perception_api__add("render::create_blend_state", (6, 6), (8, 8))
_perception_api__add("render::create_blend_state_per_target", (1, 2))
_perception_api__add("render::create_sampler", (3, 3), (10, 10))
_perception_api__add("render::create_depth_stencil_state", (3, 3), (14, 14))
_perception_api__add("render::create_rasterizer_state", (3, 3), (8, 9))
_perception_api__add("render::create_pipeline_state", (6, 6))
_perception_api__add("""render::destroy_blend_state render::destroy_sampler render::destroy_depth_stencil_state
     render::destroy_rasterizer_state render::destroy_pipeline_state render::set_pipeline_state""", (1, 1))

# Textures, render targets, depth buffers and multisampling.
_perception_api__add("render::create_texture render::create_texture_mipped", (3, 4))
_perception_api__add("render::create_texture_ex", (5, 6))
_perception_api__add("render::generate_texture_mips render::load_texture render::destroy_texture", (1, 1))
_perception_api__add("render::load_texture_mem", (1, 2))
_perception_api__add("render::load_texture_ex", (3, 3))
_perception_api__add("render::load_texture_mem_ex render::update_texture_layer", (3, 4))
_perception_api__add("render::create_texture_array", (4, 4))
_perception_api__add("render::get_texture_size render::get_texture_width render::get_texture_height", (1, 1))
_perception_api__add("render::create_render_target render::create_depth_buffer render::resolve_render_target", (2, 2))
_perception_api__add("render::create_render_target_ex render::bind_depth_texture render::create_depth_buffer_msaa", (3, 3))
_perception_api__add("render::create_depth_buffer_ex", (3, 4))
_perception_api__add("render::create_render_target_msaa", (4, 4))
_perception_api__add("render::destroy_render_target render::destroy_depth_buffer", (1, 1))
_perception_api__add("render::copy_texture", (10, 10))

# Compute and custom drawing.
_perception_api__add("render::dispatch_compute", (4, 4))
_perception_api__add("render::bind_structured_buffer render::create_texture_rw", (3, 3))
_perception_api__add("render::bind_texture_uav render::clear_texture_rw render::clear_structured_buffer", (2, 2))
_perception_api__add("render::custom_draw", (12, 12), (14, 14))
_perception_api__add("render::custom_draw_indexed", (15, 15), (18, 18))
_perception_api__add("render::draw_mesh", (10, 11))
_perception_api__add("render::custom_draw_buffer", (12, 13))
_perception_api__add("render::custom_draw_buffer_indexed render::custom_draw_buffer_instanced", (14, 15))
_perception_api__add("render::custom_draw_buffer_indexed_instanced", (16, 17))
_perception_api__add("render::draw_procedural", (4, 4), (11, 12))

# Custom state and resource updates.
_perception_api__add("render::custom_reset_render_target render::custom_restore_state render::custom_reset_viewport", (0, 0))
_perception_api__add("""render::custom_set_render_target render::custom_set_rasterizer_state
     render::custom_clear_depth_buffer""", (1, 1))
_perception_api__add("""render::custom_set_render_target_ext render::set_render_targets
     render::custom_bind_rt_as_texture render::clear_render_target""", (2, 2))
_perception_api__add("render::custom_set_depth_stencil_state", (1, 2))
_perception_api__add("render::custom_set_viewport render::custom_set_scissor", (4, 4))
_perception_api__add("render::custom_set_viewport_depth", (6, 6))
_perception_api__add("""render::custom_bind_texture render::bind_textures render::bind_samplers
     render::bind_constant_buffers""", (3, 3))
_perception_api__add("render::custom_bind_constant_buffer", (4, 5))
_perception_api__add("render::custom_clear_render_target render::clear_depth_stencil", (5, 5))
_perception_api__add("render::custom_update_texture", (6, 7))
_perception_api__add("render::update_structured_buffer", (2, 4))

# Timing and diagnostics.
_perception_api__add("""render::get_fps render::get_frame_index render::get_gpu_name
     render::get_gpu_frame_ms render::get_render_thread_frame_ms
     render::create_gpu_timer""", (0, 0))
_perception_api__add("""render::destroy_gpu_timer render::gpu_timer_begin render::gpu_timer_end
     render::get_gpu_timer_ms""", (1, 1))
_perception_api__add("render::set_debug_name", (3, 3))

# Sidebar sections. Vector-backed widget factories are free functions.
_perception_api__add("create_sidebar_section", (2, 2), result="sidebar_section_t")
_perception_api__add("create_sidebar_separator", (0, 0))
_perception_api__members("sidebar_section_t", "create_separator", 0)
_perception_api__members("sidebar_section_t", "set_active create_keybind create_spinner", 1)
_perception_api__members("sidebar_section_t", "create_label create_button create_checkbox create_colorpicker", 2)
_perception_api__members("sidebar_section_t", "create_inline_button create_inline_text_input create_text_input", 3)
_perception_api__members("sidebar_section_t", "create_text_editor", 4)
_perception_api__members("sidebar_section_t", "create_slider create_slider_icon create_value_input create_progress_bar", 5)
_perception_api__members("sidebar_section_t", "create_range_slider", 6)
_perception_api__add("create_options", (4, 4), result="options_t")
_perception_api__add("create_multi_options", (4, 4), result="multi_options_t")
_perception_api__add("create_dropdown", (4, 4), result="dropdown_t")
_perception_api__add("create_multi_dropdown", (4, 4), result="multi_dropdown_t")
_perception_api__add("create_list", (8, 8), result="list_t")
_perception_api__add("create_tabs", (3, 3), result="tabs_t")
_perception_api__add("create_table", (5, 5), result="table_t")

# The editor lacks set_active; custom widget_t has its own interface.
_perception_api__members("""label_t button_t checkbox_t slider_t slider_icon_t value_input_t
         inline_button_t inline_text_input_t keybind_t progress_bar_t spinner_t
         range_slider_t text_input_t colorpicker_t options_t multi_options_t
         dropdown_t multi_dropdown_t list_t tabs_t table_t""", "set_active set_tooltip on_change", 1)
_perception_api__members("text_editor_t", "set_tooltip on_change", 1)
_perception_api__members("label_t", "set_text", 1)
_perception_api__members("button_t colorpicker_t", "attach_to", 1)
_perception_api__value_widgets = "checkbox_t slider_t slider_icon_t value_input_t options_t dropdown_t tabs_t colorpicker_t"
_perception_api__members(_perception_api__value_widgets, "get", 0)
_perception_api__members(_perception_api__value_widgets, "set", 1)
_perception_api__members("multi_options_t multi_dropdown_t", "get_mask", 0)
_perception_api__members("multi_options_t multi_dropdown_t", "set_mask", 1)
_perception_api__members("list_t", "get_selected size", 0)
_perception_api__members("list_t", "set_selected", 1)
_perception_api__members("keybind_t", "bind", 5)
_perception_api__members("keybind_t", "is_active binding_count", 0)
_perception_api__members("progress_bar_t", "set", 1)
_perception_api__members("range_slider_t", "get_lo get_hi", 0)
_perception_api__members("range_slider_t", "set", 2)
_perception_api__members("table_t", "clear size", 0)

# Text and vector operations take the target as an explicit argument.
_perception_api__add("get", (1, 1))
_perception_api__add("set", (2, 2))
_perception_api__add("set_items", (3, 3))
_perception_api__add("add_row", (2, 2))

# Frames, layers, custom widgets and context menus.
_perception_api__add("create_frame create_default_frame create_draggable_frame create_popup", (4, 4), result="frame_t")
_perception_api__add("get_focused_frame", (0, 0), result="frame_t")
_perception_api__add("ui_is_focused", (0, 0))
_perception_api__add("anchor_or", (2, 2))
_perception_api__add("create_layer", (3, 3), result="layer_t")
_perception_api__add("get_default_layer", (0, 0), result="layer_t")
_perception_api__add("layer_count", (0, 0))
_perception_api__add("create_widget", (4, 4), result="widget_t")
_perception_api__add("create_menu", (0, 0), result="menu_t")
_perception_api__members("frame_t widget_t", "set_pos set_size set_anchors remove_hook", 1)
_perception_api__members("frame_t widget_t", "set_float install_hook", 2)
_perception_api__members("frame_t", "get_pos get_size is_visible set_focused", 0)
_perception_api__members("frame_t", "set_visible attach", 1)
_perception_api__members("layer_t", "promote_to_top frame_count", 0)
_perception_api__members("layer_t", "set_visible", 1)
_perception_api__members("widget_t", "set_active set_tooltip", 1)
_perception_api__members("menu_t", "add_item", 4)
_perception_api__members("menu_t", "add_separator", 0)
_perception_api__members("menu_t", "attach_to", 1)

# File picker, theme and notifications.
_perception_api__add("create_file_picker", (4, 4), result="file_picker_t")
_perception_api__members("file_picker_t", "open close", 0)
_perception_api__add("get_selected", (1, 1))
_perception_api__add("is_dark_theme gui_active", (0, 0))
_perception_api__add("set_dark_theme", (1, 1))
_perception_api__add("get_theme_color", (1, 1), result="color")
_perception_api__add("set_theme_color", (2, 2))
_perception_api__add("show_toast", (3, 3))

# Sound resources and playback instances.
_perception_api__add("load_sound", (1, 1), result="sound_t")
_perception_api__add("stop_all_sounds", (0, 0))
_perception_api__members("sound_t", "play", 3)
_perception_api__members("sound_inst_t", "is_playing stop", 0)
_perception_api__members("sound_inst_t", "set_volume set_pan", 1)

# Entries below are confirmed by compile-only probes (0 and 19 arguments). Counts are
# overload sets: cpu_t.start has an undocumented start(int64, int64) beside the 4-argument form.
_perception_api__add("set_thread_priority", (1, 1))

# Unicorn emulator.
_perception_api__add("cpu_create cpu_active", (0, 0), result="cpu_t")
_perception_api__add("cpu_create_process", (2, 2), result="cpu_t")
_perception_api__add("prot_or", (2, 2), result="uc_prot")
_perception_api__members("cpu_t", "is_open emu_stop flush_code get_last_exception get_exception_address", 0)
_perception_api__members("cpu_t", "reg_read64 reg_read128 reg_read256", 1)
_perception_api__members("cpu_t", "mem_write mem_read reg_write64 reg_write128 reg_write256 hook_add", 2)
_perception_api__members("cpu_t", "mem_map setup_stack", 3)
_perception_api__members("cpu_t", "start", 2, 4)

# Zydis encoder, decoder and builder.
_perception_api__add("zydis_encode", (1, 1), result="std::vector")
_perception_api__add("""zydis_nop_fill zydis_mnemonic_from_string zydis_mnemonic_to_string
     zydis_register_from_string zydis_register_to_string zydis_builder_build""", (1, 1))
_perception_api__add("zydis_encode_absolute zydis_disasm push_bytes", (2, 2))
_perception_api__add("zydis_decoded_to_request", (2, 2), result="zydis_req_t")
_perception_api__members("zydis_req_t", "get_mnemonic get_machine_mode get_operand_count", 0)
_perception_api__members("zydis_req_t", "set_mnemonic set_machine_mode set_operand_count set_branch_type "
                         "set_branch_width", 1)
_perception_api__members("zydis_req_t", "set_operand_reg set_operand_imm", 2)
_perception_api__members("zydis_req_t", "set_operand_ptr", 3)
_perception_api__members("zydis_req_t", "set_operand_mem", 6)
_perception_api__members("zydis_builder_t", "clear push_int3 push_ret get_count", 0)
_perception_api__members("zydis_builder_t", "set_machine_mode set_base_address push push_byte push_u16 push_u32 "
                         "push_u64 push_nop", 1)

# Processes and kernel memory. The template members __rvm<T>/__wvm<T> answer a wrong
# count with `no method`, so they carry no arity.
_perception_api__add("ref_process", (1, 1), result="proc_t")
_perception_api__add("kernel::get_ntoskrnl_base", (0, 0))
_perception_api__add("kernel::__read_virtual_memory kernel::__read_physical_memory", (2, 2))
_perception_api__add("kernel::__write_virtual_memory kernel::__write_physical_memory", (3, 3))
_perception_api__add("""kernel::read_virtual_memory kernel::write_virtual_memory
     kernel::read_physical_memory kernel::write_physical_memory""", (4, 4))
_perception_api__add("kernel::get_physical_address", (2, 3))
_perception_api__members("proc_t", """base_address peb pid alive get_eprocess get_dtb restore_to_original_dtb
         get_module_list get_all_tebs""", 0)
_perception_api__members("proc_t", """is_valid_address override_dtb get_all_possible_dtbs_for_address
         ru8 ru16 ru32 ru64 r8 r16 r32 r64 rf32 rf64 r128 r256 r512 get_module_base get_module_size
         virtual_query get_vad_snapshot alloc_vm free_vm""", 1)
_perception_api__members("proc_t", """hittest_address_for_all_dtbs rs rws wu8 wu16 wu32 wu64 w8 w16 w32 w64
         wf32 wf64 ws wws w128 w256 w512 get_proc_address get_import_rdata_address scan_string
         scan_wstring scan_pointer scan_u64 scan_u32 scan_float scan_double""", 2)
_perception_api__members("proc_t", "rvm find_code_pattern find_all_code_patterns read_pointer_array", 3)
_perception_api__members("proc_t", "wvm", 2, 3)
_perception_api__members("module_info_t", "name base size", 0)
_perception_api__members("vad_region_t", "start size protection heap_likely", 0)

# Windows, input injection and the clipboard.
_perception_api__add("get_all_hwnds", (0, 0), result="std::vector")
_perception_api__add("copy_from_clipboard mouse_left_click mouse_right_click mouse_middle_click", (0, 0))
_perception_api__add("""process_name title class_name get_window_title get_window_class set_foreground_window
     get_window_thread_id get_window_process_id copy_to_clipboard win_key_down win_key_up
     mouse_scroll""", (1, 1))
_perception_api__add("find_window", (1, 2))
_perception_api__add("win_key_press send_char send_key mouse_move mouse_move_relative", (2, 2))
_perception_api__add("capture_window_to_file", (2, 3))
_perception_api__add("capture_window", (3, 3))
_perception_api__add("post_message send_mouse_input", (4, 4))
_perception_api__members("window_info_t", "hwnd pid tid", 0)

# Network. ws_t.close and udp_t.close differ: only a resolved receiver is checked.
_perception_api__add("http_get", (2, 3), result="http_response_t")
_perception_api__add("http_post", (4, 5), result="http_response_t")
_perception_api__add("ws_connect", (2, 2), result="ws_t")
_perception_api__add("udp_create", (0, 0), result="udp_t")
_perception_api__add("last_sender_addr", (1, 1))
_perception_api__add("send_text send_binary", (2, 2))
_perception_api__add("bind", (3, 3))
_perception_api__add("send_to", (4, 4))
_perception_api__members("http_response_t", "ok", 0)
_perception_api__members("ws_t", "is_open recv poll", 0)
_perception_api__members("ws_t", "close", 1)
_perception_api__members("udp_t", "is_open last_sender_port close", 0)
_perception_api__members("udp_t", "recv", 1)

# Render readback and capture; readback_get also has a pointer form.
_perception_api__add("""render::readback_buffer_async render::readback_state render::readback_ready
     render::readback_size render::readback_cancel render::capture_state render::capture_backbuffer
     render::capture_backbuffer_to_file""", (1, 1))
_perception_api__add("render::buffer_cpu_ptr render::capture_render_target_to_file", (2, 2))
_perception_api__add("render::readback_get", (1, 1), (3, 3))
_perception_api__members("layer_t", "unregister_from_taskbar", 0)
_perception_api__members("layer_t", "register_in_taskbar", 1)

# Compiler-confirmed method results, read only to follow a call chain such as s.play(...).stop().
_PERCEPTION_API_MEMBER_RESULT_TYPES = {
    "sound_t.play": "sound_inst_t",
    "sidebar_section_t.create_button": "button_t",
    "proc_t.virtual_query": "vad_region_t",
    "proc_t.get_module_list": "std::vector",
    "proc_t.r128": "std::array",
}
# Host types whose whole method list is documented and confirmed: any other method is `no method`.
_PERCEPTION_API_CLOSED_TYPES = frozenset(("key_state_t",))
# Host types a script cannot declare again at file scope, each confirmed with the compiler (2026-12-22).
_PERCEPTION_API_TYPES = frozenset("""
vec2 vec3 vec4 quat mat4 atomic_int32 atomic_int64 spinlock regex mutex lock_guard cond_var json_value color module_info_t
vad_region_t proc_t thread_priority sound_inst_t sound_t zydis_machine_mode zydis_branch_type zydis_branch_width zydis_req_t
zydis_builder_t window_info_t uc_reg uc_prot uc_hook cpu_t http_response_t ws_message_t ws_t udp_t key_state_t ui_anchor
ui_edge ui_align ui_layout ui_hook ui_callback widget_attr ui_color keybind_mode toast_kind label_t button_t checkbox_t
slider_t slider_icon_t value_input_t options_t multi_options_t dropdown_t multi_dropdown_t list_t inline_button_t
inline_text_input_t tabs_t keybind_t progress_bar_t spinner_t range_slider_t table_t text_input_t text_editor_t colorpicker_t
widget_t frame_t layer_t menu_t file_picker_t sidebar_section_t
""".split())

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
    'switch',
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
BRACKET = re.compile(r"[(){}\[\]]")
BRACE = re.compile(r"[{}]")
_DEC_DIGITS = r"[0-9](?:'?[0-9])*"
_HEX_DIGITS = r"[0-9A-Fa-f](?:'?[0-9A-Fa-f])*"
_BIN_DIGITS = r"[01](?:'?[01])*"
_NUM_SUFFIX = r"(?:[A-Za-z_]\w*)?"
SYNTAX_NUMBER_BODY = (rf"(?:0[xX](?:(?:{_HEX_DIGITS}(?:\.(?:{_HEX_DIGITS})?)?|\.{_HEX_DIGITS})"
                      rf"[pP][+-]?{_DEC_DIGITS}|{_HEX_DIGITS}){_NUM_SUFFIX}|"
                      rf"0[bB]{_BIN_DIGITS}{_NUM_SUFFIX}|"
                      rf"(?:{_DEC_DIGITS}(?:\.(?:{_DEC_DIGITS})?)?|\.{_DEC_DIGITS})"
                      rf"(?:[eE][+-]?{_DEC_DIGITS})?{_NUM_SUFFIX})")
# Keep adjacent `>` closers separate; unlike `>>`, `<<` cannot close or open two nested types.
SYNTAX_TOKEN = re.compile(SYNTAX_NUMBER_BODY + r"|[A-Za-z_]\w*|"
                          r"::|->|=>|==|!=|<<=?|<=|>=|&&|\|\||[^\s]")
SYNTAX_NUMBER = re.compile(SYNTAX_NUMBER_BODY + r"$")
_PP_NUMBER = r"(?:[0-9]|\.[0-9])(?:[eEpP][+-]|[\w.'])*"
_IDENT_OR_NUMBER = re.compile(r"([A-Za-z_]\w*)|" + _PP_NUMBER)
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
_ATTR_ONE = r"[A-Za-z_][\w:]*\s*(?:\((?:[^()]|\([^()]*\))*\))?"
ATTRIBUTE = re.compile(rf"\[\[\s*{_ATTR_ONE}(?:\s*,\s*{_ATTR_ONE})*\s*\]\]")

# Enma keywords, built-in scalar types and the casts: never a declaration's name, never an undeclared use.
KEYWORDS = frozenset("""
if else for while do switch case default break continue return goto try catch throw defer
struct class enum union namespace using template typename typedef operator sizeof offsetof alignof decltype
const constexpr static inline mutable explicit virtual override final friend public private protected delegate mutex
new delete this true false nullptr auto void bool char wchar int8 int16 int32 int64 uint8 uint16 uint32 uint64
float32 float64 string wstring static_cast reinterpret_cast const_cast dynamic_cast static_assert alignas requires
noexcept
""".split())
# A statement's first word may not start a declaration, so a line starting with one is never read as one.
NOT_A_STATEMENT_HEAD = frozenset("""
if else for while do switch case default break continue return try catch throw defer template struct class enum union
namespace using public private protected delegate static_assert
""".split())

# `float64 vec3_length(` / `const int64 MAP_GRID =` / `std::vector<row_t> g_rows;` - a declaration at any indent.
DECL = re.compile(r"^\s*(?:(?:const|static|inline|mutable|explicit|virtual)\s+)*"
                  r"(?:[\w:]+(?:<[^;{}()]*>)?(?:\s*[*&]+)?\s+)+"
                  r"([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*(?=[(=;,{])")
# A further declarator: `const int32 FIRST = 0, SECOND = 1;` (possibly wrapped at the comma).
MORE_DECL = re.compile(r",\s*([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*=(?!=)")
_TEMPLATE_PREFIX = r"template\s*<([^>]*)>"
TEMPLATE_HEAD = re.compile("^" + _TEMPLATE_PREFIX)
# The same shape is an infix expression unless the context supplies a declaration or the head names a type.
_DECL_PAIR = (r"(?:(?:const|constexpr|static|inline|mutable|explicit|virtual)\s+)*"
              r"(?P<type>(?!template\b)(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)(?:\s*<[^;{}()]*>)?(?:\s+const\b)?"
              r"(?:(?P<indirect>\s*[*&]+\s*(?:const\b\s*)?)|\s+)(?P<name>[A-Za-z_]\w*)\s*")
PARAM_DECL = re.compile(r"\s*" + _DECL_PAIR + r"(?=$|[)\[;,]|=(?!=)|:(?!:))")
STMT_DECL = re.compile(r"(?:^|(?<=[;{}]))[ \t]*(?:" + _TEMPLATE_PREFIX + r"\s*)?" + _DECL_PAIR
                       + r"(?=[(;,\[\{]|=(?!=))", re.M)
ACCESS_LABEL = re.compile(r"(?:public|protected|private)\s*:\s*")
ACCESS_METHOD = re.compile(r'\b' + ACCESS_LABEL.pattern + _DECL_PAIR + r'(?=\()')
PLAIN_DECLARATORS = re.compile(r"(?:,\s*[A-Za-z_]\w*\s*)+;")
NEXT_DECL = re.compile(r"\s*[*&]*\s*([A-Za-z_]\w*)\s*(?=$|[(;,\[{]|=(?!=))")
# A closed template argument list can contain commas; an unmatched `<` may just be a comparison.
DECL_DELIMITER = re.compile(r"<[\w:,*&\s<>]*>|[,;(){}\[\]]")
LOOP_OR_CATCH = re.compile(r"\b(?:for|catch)\s*\(")
_LAMBDA_TYPE = r"(?:typename|class)\s+[A-Za-z_]\w*"
LAMBDA_HEAD = re.compile(r"(?:(?<![\w)\]])|(?<=\breturn))\[(?=\s*[&=\]A-Za-z_])")
LAMBDA_CAPTURE = re.compile(r"\s*&?\s*(?P<name>[A-Za-z_]\w*)\s*(?:(?P<init>=(?!=))|\Z)")
LAMBDA_TYPES = re.compile(rf"\s*<\s*(?P<types>{_LAMBDA_TYPE}(?:\s*,\s*{_LAMBDA_TYPE})*)\s*>")
LAMBDA_BODY_TAIL = re.compile(r"\s*(?:(?:mutable|noexcept|constexpr)\b\s*)*"
                              r"(?:->\s*(?:decltype\s*\((?:[^(){};]|\([^(){};]*\))*\)\s*|[\w:<>,*&\s]+))?")
# A whole, unqualified `&name` argument: not an infix &, &&, member or namespace access.
ADDRESS_ARG = re.compile(r"[(,]\s*&\s*([A-Za-z_]\w*)\s*(?=[,)])")
# A tuple-returning function declaration, which the ordinary declaration pattern does not cover.
TUPLE_DECL = re.compile(r"^\s*\([\w:<>,\s*&]*\)\s+([A-Za-z_]\w*)\s*\(")
# The same anywhere on a line. The comma tells it from a cast: `{ (void) f(x); }`.
INLINE_TUPLE_DECL = re.compile(r"\([\w:<>\s*&]*,[\w:<>,\s*&]*\)\s*([A-Za-z_]\w*)\s*\(")
BEFORE_TUPLE_DECL = re.compile(r"(?:^|[;{}])[ \t]*(?:" + ACCESS_LABEL.pattern + r")?(?:" + _TEMPLATE_PREFIX + r"\s*)?"
                               r"(?:(?:static|inline|constexpr|virtual)\s+)*\Z", re.M)
TYPE_DECL = re.compile(r"^\s*(?:struct|class|enum(?:\s+(?:class|struct))?)\s+(?!(?:class|struct)\b)([A-Za-z_]\w*)")
USING_DECL = re.compile(r"^\s*using\s+(?!(?:namespace|enum)\b)([A-Za-z_]\w*)\b(?!\s*::)")
# `using util::depth;` brings `depth` into scope; `util` is not declared by it.
USING_NAME = re.compile(r"^[ \t]*using\s+(?:typename\s+)?(?:[A-Za-z_]\w*\s*(?:<[^;<>]*>)?\s*::\s*)+([A-Za-z_]\w*)\s*;", re.M)
DELEGATE_DECL = re.compile(r"^\s*delegate\s+[\w:<>,\s*&]+?([A-Za-z_]\w*)\s*\(")
ENUM_BODY = re.compile(r"\benum\s+(?:[\w:]+\s*)?(?::\s*[\w:]+\s*)?\{([^}]*)\}")
BINDING = re.compile(r"\bauto\s*\(([^)]*)\)")
# `int32 (*cb)(int32)`: a function-pointer declarator, as a parameter or a variable.
FUNCTION_POINTER = re.compile(r"\(\s*[*&]\s*([A-Za-z_]\w*)\s*\)\s*\(")
# A file-scope function definition: `ret name(params) {`, at column 0, body and all.
FUNC_DEF = re.compile(r"^((?:[\w:]+(?:<[^;{}()]*>)?(?:\s*[*&]+)?\s+)+|\([\w:<>,\s*&]*\)\s+)([A-Za-z_]\w*)\s*\(")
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
                       r"(?:[\w:]+(?:<[^;{}()]*>)?(?:\s*[*&]+)?\s+)+([A-Za-z_]\w*)\s*\(")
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
    unknown_value = None  # the name, for an `undeclared` finding about an unknown lower-case value

    def __init__(self, rule, file, line, message, *, offsets=(), advisory=False, hint=None):
        self.rule, self.file, self.line, self.message = rule, file, line, message
        self.offsets, self.advisory, self.hint = offsets, advisory, hint

    def __str__(self):
        return f"{self.file}:{self.line}: {self.rule}: {self.message}"

    def as_dict(self):
        # `hint` (0.3.0) is optional and additive: present only when a repair is certain.
        out = {"rule": self.rule, "file": self.file, "line": self.line, "message": self.message}
        if self.hint:
            out["hint"] = self.hint
        return out


def literal_start(text, quote):
    """Include an exact encoding or raw prefix in the literal span returned by lex (which begins at its quote). The
    whole word before the quote must be the prefix, so the tail of a longer name (xL"a") stays code."""
    start = quote
    while start and (text[start - 1].isalnum() or text[start - 1] == "_"):
        start -= 1
    return start if text[start:quote] in LITERAL_PREFIXES else quote


def literal_ranges(text):
    """Literal byte ranges, widened to include an exact encoding or raw prefix."""
    return [(literal_start(text, a), b) for kind, a, b in lex(text) if kind == "literal"]


def mask_literals(text, ranges=None):
    """`text` with every string and char literal turned into digits, positions and newlines kept. Masking to digits
    (not to spaces) leaves the line ending in a token, which is what `stmt` reads. The lexer starts its literal span at the
    quote, so include only an exact lexical prefix (L"a" masks to 0000, not the symbol L000)."""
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
        self.used = None
        self.generic = self.classes = None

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
            self.stmts = list(split_statements(self.text))
        return self.stmts

    def line_uses(self):
        """uses() of every line, none for a `#` line, read back with decode_uses(). `undeclared` and `type-order` both
        read every line. Stored flat as (name, offset << 1 | is_call, ...) with one string per name: a tuple per use
        held 39 MB on a 107k-line bundle."""
        if self.used is None:
            names, used = {}, []
            for line in self.lines:
                flat = () if line.startswith("#") else tuple(
                    item for name, offset, is_call in uses(line)
                    for item in (names.setdefault(name, name), offset << 1 | is_call))
                used.append(flat)
            self.used = used
        return self.used


def decode_uses(found):
    """(name, offset, is_call) for one line of Unit.line_uses()."""
    items = iter(found)
    for name, code in zip(items, items):
        yield name, code >> 1, bool(code & 1)


def split_statements(text):
    depth, start = 0, 0
    for m in BRACKETS.finditer(text):
        ch, i = m.group(0), m.start()
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
            if depth == 0 and ch == "}":
                yield trim(start, text[start:i + 1])
                start = i + 1
        elif depth == 0:
            yield trim(start, text[start:i])
            start = i + 1


def trim(start, text):
    """(offset, text) with the blank lines and `#line` frames flatten leaves in front of a statement dropped: the first
    declaration of every inlined file sits behind one, and a head that starts `#line` matches no declaration."""
    while True:
        nl = text.find("\n")
        if nl == -1 or (text[:nl].strip() and not text.startswith("#")):
            return start, text
        start, text = start + nl + 1, text[nl + 1:]


def span_index(spans):
    """Sorted, disjoint (start, end) spans - statement extents, say - as the (starts, ends) lists in_span() bisects."""
    return [a for a, _ in spans], [b for _, b in spans]


def merge_spans(spans):
    """Any (start, end) spans as sorted, disjoint ones covering the same offsets."""
    out = []
    for a, b in sorted(spans):
        if out and a <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], b))
        else:
            out.append((a, b))
    return out


def in_span(index, at):
    """Whether start <= at < end for one span of a span_index()."""
    starts, ends = index
    k = bisect.bisect_right(starts, at) - 1
    return k >= 0 and at < ends[k]


def identifiers(text, start=0, end=None):
    """Consume pp-numbers whole so neither exponents nor suffixes become names."""
    for m in _IDENT_OR_NUMBER.finditer(text, start, len(text) if end is None else end):
        if m[1]:
            yield m


def uses(line):
    """(name, offset, is_call) for every identifier in `line` that names something in this scope: a member (`x.f`), a
    qualified name (`std::format`, `vk::f1`) and a namespace qualifier are all skipped, so the rules never have to know
    about them."""
    for m in identifiers(line):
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
    for m in INLINE_TUPLE_DECL.finditer(text):
        if not BEFORE_TUPLE_DECL.search(text, max(0, m.start() - 256), m.start()):
            continue
        after = BODY_TAIL.match(text, paren_end(text, m.end()) + 1).end()
        if text[after:after + 1] in ('{', ';'):
            names.add(m[1])
            param_starts.add(m.end())
    for m in LOOP_OR_CATCH.finditer(text):
        if d := PARAM_DECL.match(text, m.end()):
            if declaration_type(d, types):
                names.add(d['name'])
                if text[d.end():d.end() + 1] not in (':', ')'):
                    names.update(further_names(text, d.end()))
    for fn in lambda_definitions(text, 0, len(text)):
        names.update(name for name, _, _, _ in fn.declarations())
    for start in param_starts:
        end = paren_end(text, start)
        if end == len(text):
            continue
        after = BODY_TAIL.match(text, end + 1).end()
        tail = text[after:after + 1]
        definition = tail == '{'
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
    # After a type: `x = (*fp)(1)` is a call through a pointer, not a declarator.
    names.update(m[1] for m in FUNCTION_POINTER.finditer(text)
                 if re.search(r"[\w>]\s*$", text[max(0, m.start() - 32):m.start()]))
    names.update(USING_NAME.findall(text))
    return names - KEYWORDS


_TEXT_INDEXES = {}
_SAME_BRACKETS = object()


def text_index(text, build):
    """build(text), computed once per text: several rules index the same whole-unit text. The slot holds the text
    itself, so its id cannot be reused while the entry lives. main() clears the cache when it returns."""
    indexes = _text_slot(text)
    if build not in indexes:
        source = indexes.get(_SAME_BRACKETS)
        indexes[build] = (text_index(source, build) if source is not None and build in BRACKET_INDEXES
                          else build(text))
    return indexes[build]


def _text_slot(text):
    slot = _TEXT_INDEXES.get(id(text))
    if slot is None or slot[0] is not text:
        if len(_TEXT_INDEXES) >= 8:
            _TEXT_INDEXES.clear()
        slot = _TEXT_INDEXES[id(text)] = (text, {})
    return slot[1]


def same_brackets(text, source):
    """Declare that text has every bracket of source at the same offset, so bracket-only indexes are shared."""
    if text is not source:
        _text_slot(text)[_SAME_BRACKETS] = source


class BracketPairs:
    """Opener offset -> closer offset, paired like the declarator walks' mixed stack: a closer that does not match the
    innermost opener is passed over. Two offset arrays, not a dict: a dict of boxed ints held 7 MB on a 107k-line
    bundle."""

    __slots__ = ('opens', 'closes')

    def __init__(self, text):
        opens, closes, stack = array('q'), array('q'), []
        for m in BRACKET.finditer(text):
            ch = m[0]
            if ch in OPEN:
                stack.append((ch, len(opens)))
                opens.append(m.start())
                closes.append(-1)
            elif stack and stack[-1][0] + ch in ('()', '[]', '{}'):
                closes[stack.pop()[1]] = m.start()
        self.opens, self.closes = opens, closes

    def get(self, at):
        k = bisect.bisect_left(self.opens, at)
        if k < len(self.opens) and self.opens[k] == at and self.closes[k] >= 0:
            return self.closes[k]
        return None


def statement_declarations(text):
    """The STMT_DECL matches that start a statement. The walk is shared by every rule that asks about the same text;
    only the offsets are kept and each match is redone on demand, as 30k Match objects held 5 MB."""
    match = STMT_DECL.match
    return (match(text, at) for at in text_index(text, _statement_declarations))


def _statement_declarations(text):
    """A newline inside parentheses or brackets does not start a declaration, but an inner block can."""
    stack, out = [], array('q')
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
            out.append(decl.start())
    return out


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
            for bracket in BRACKET.finditer(unit.lines[i]):
                ch = bracket[0]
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
    if previous in BLOCK_TAIL_WORDS and next((t for t in reversed(recent) if t not in BLOCK_TAIL_WORDS), "") in (")", "]"):
        return False
    return bool(IDENT.fullmatch(previous) or previous == ">")


SF_OPEN, SF_INITIALIZER, SF_PENDING, SF_LAST, SF_NUMBER, SF_BAD_COMMA, SF_KIND = range(7)


def separator_frame(opening, initializer=False, kind=""):
    return [opening, initializer, False, None, False, False, kind]


def separator_report(out, unit, token, message, hint=None):
    file, line = unit.at(unit.line_of(token.start()))
    out.append(Finding("separator", file, line, message, hint=hint))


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
                                 "expected `,` before `{` - this sibling braced initializer entry starts here",
                                 "add a comma between the entries")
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
                                 f"expected `,` before numeric initializer element `{value}`",
                                 "add a comma between the entries")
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


# A body-less function declaration at file scope: `[extern] uint32 ticks();`, `uint32 ticks(int32, std::string);`.
PROTOTYPE = re.compile(r"(?:extern\s+)?" + _DECL_PAIR + r"\((?P<params>[^(){};]*)\)\s*")
UNNAMED_PARAM = re.compile(r"\s*(?:const\s+)?(?P<type>[A-Za-z_][\w:]*)(?:\s*<[^;{}()]*>)?[\s*&]*")
# Words after which a name starts an expression rather than being declared.
EXPRESSION_WORDS = frozenset("return else do case throw defer co_return co_await co_yield new delete in and or not "
                             "bitand bitor xor compl".split())
UNEVALUATED = frozenset("decltype sizeof noexcept alignof typeid".split())
CONTROL_WORDS = frozenset("if while switch for return".split())
BODY_AFTER = re.compile(r"\s*(?:(?:const|noexcept|override|final|mutable)\b\s*)*(?:->[^{};=]*)?\{")
AUTO_PARAM = re.compile(r"[(,]\s*(?:const\s+)?auto\b")
SCOPE_NAMESPACE = re.compile(r"(?:^|[\s;])(inline\s+)?namespace(?:\s+([A-Za-z_][\w:]*))?\s*$")
SCOPE_TYPE = re.compile(r"\b(?:struct|class|union|enum)\b")
OPERAND_BEFORE = "=(,[{;}+-/%!~^|?:<>*&"
# Words a plain call may follow: `return ticks()`, `else ticks();`, `a and ticks()`.
CALL_AFTER_WORDS = frozenset("return else do case throw defer co_return co_await co_yield and or not".split())
CAST = re.compile(r"\(\s*(?:const\s+)?[A-Za-z_][\w:]*[\s*&]*\)")
OUT_OF_LINE = re.compile(r"(?<![\w:])[A-Za-z_]\w*\s*(?:<[^;{}()]*>)?\s*::\s*~?[A-Za-z_][\w:]*\s*\(")
DLL_ATTRIBUTE = re.compile(r"(?:\[\[|,)\s*dll\s*\(")
IF_CONSTEXPR = re.compile(r"\bif\s+constexpr\s*\(")


def brace_scopes(text):
    """[open, close, kind, name, parent] for every `{...}`. kind is namespace (name None when anonymous or inline),
    type, enum or block."""
    scopes, stack, last = [], [], 0
    for m in re.finditer(r"[;{}]", text):
        ch, i = m[0], m.start()
        if ch == "{":
            head = re.sub(r"(?m)^#.*$", "", text[last:i]).strip()
            if ns := SCOPE_NAMESPACE.search(head):
                kind, name = "namespace", None if ns[1] else ns[2]
            elif SCOPE_TYPE.search(head) and "(" not in head and "=" not in head:
                kind, name = "enum" if re.search(r"\benum\b", head) else "type", None
            else:
                kind, name = "block", None
            scopes.append([i, len(text), kind, name, stack[-1] if stack else None])
            stack.append(len(scopes) - 1)
        elif ch == "}" and stack:
            scopes[stack.pop()][1] = i
        last = i + 1
    return scopes


def innermost(scopes, opens, offset):
    k = bisect.bisect_left(opens, offset) - 1
    while k >= 0 and scopes[k][1] < offset:
        k = -1 if scopes[k][4] is None else scopes[k][4]
    return k


WORD = re.compile(r"\w+")


def word_sites(text, names, start=0):
    """The match of each whole word of `text` that is one of `names`, in one scan. An alternation of the names is
    tried name by name at every word: 1.2 s for 550 names in 4 MB, against 0.1 s."""
    return (m for m in WORD.finditer(text, start) if m[0] in names)


def word_before(text, i):
    j = i
    while j and (text[j - 1].isalnum() or text[j - 1] == "_"):
        j -= 1
    return text[j:i + 1], j


def back_token(unit, at):
    """Index of the last code character before `at`, skipping space and `#line` frames; -1 at the start."""
    text, i = unit.text, at - 1
    while i >= 0:
        if text[i].isspace():
            i -= 1
        elif unit.lines[line := unit.line_of(i)].startswith("#"):
            i = unit.starts[line] - 1
        else:
            break
    return i


def is_word(text, i):
    return i >= 0 and (text[i].isalnum() or text[i] == "_")


def statement_openers(text, start):
    """(statement start, unclosed `(` and `[` offsets innermost first) around `start`. Any brace or `;` outside
    brackets ends the scan, so a statement after a block or a lambda body starts there."""
    openers, depth, i = [], 0, start - 1
    while i >= 0:
        ch = text[i]
        if ch in ")]":
            depth += 1
        elif ch in "([":
            if depth:
                depth -= 1
            else:
                openers.append(i)
        elif ch in ";{}" and not depth:
            break
        i -= 1
    return i + 1, openers


def top_level_assign(text, begin, end):
    depth = 0
    for i in range(begin, end):
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "=" and not depth and text[i - 1] not in "=!<>" and text[i + 1:i + 2] != "=":
            return True
    return False


def declares_before(unit, j, types):
    """Whether the word ending at `j` is declared here (`S s(`, `auto (`) rather than called (`run(`)."""
    text = unit.text
    word, w = word_before(text, j)
    if word in types or word in KEYWORDS and word not in CONTROL_WORDS:
        return True
    k = back_token(unit, w)
    return (is_word(text, k) and word_before(text, k)[0] not in EXPRESSION_WORDS) or (k >= 0 and text[k] in "*&>"
                                                                                    and text[k - 1:k + 1] != "->")


def plain_call(unit, start, end, scopes, opens, types):
    """Whether an occurrence of a prototyped name is an evaluated plain call `name(...)`: after `;` or a brace in a
    body, `(`, `[`, an argument `,`, `=`, `!`, `?`, `:`, `return`, a control head, a cast or an operator after a
    value, outside parameter lists, declarations and unevaluated operands. Anything else - a declaration, an address,
    a member, a qualified name, a definition - is not, and drops the name."""
    text = unit.text
    after = skip_space(text, end, len(text))
    if text[after:after + 1] != "(" or BODY_AFTER.match(text, matching_bracket(text, after, "(", ")") + 1):
        return False
    k = innermost(scopes, opens, start)
    kind = scopes[k][2] if k >= 0 else "file"
    begin, openers = statement_openers(text, start)
    if kind == "enum" or kind != "block" and not top_level_assign(text, begin, openers[-1] if openers else start):
        return False  # outside a body only an initializer is evaluated
    for p in openers:
        if text[p] == "[":
            close = skip_space(text, matching_bracket(text, p, "[", "]") + 1, len(text))
            if text[close:close + 1] in ("(", "{"):
                return False  # a lambda capture
            continue
        j = back_token(unit, p)
        word = word_before(text, j)[0] if is_word(text, j) else ""
        if word in UNEVALUATED or (word not in CONTROL_WORDS and BODY_AFTER.match(
                text, matching_bracket(text, p, "(", ")") + 1)):
            return False  # a parameter list, a member init list, an unevaluated operand
        if word and declares_before(unit, j, types):
            return False
        if not word and j >= 0 and text[j] not in OPERAND_BEFORE + ")]":
            return False
    i = back_token(unit, start)
    while i >= 0:
        ch = text[i]
        if ch == "." or text[i - 1:i + 1] in ("::", "->"):
            return False
        if ch in ";{}":
            return kind == "block"
        if ch in "([=!?:+-/%^|~":
            return True
        if ch == ",":
            return bool(openers)  # a top-level comma separates declarators
        if is_word(text, i):
            return word_before(text, i)[0] in CALL_AFTER_WORDS
        if ch == ")":
            q, depth = i, 0
            while q >= 0:
                depth += (text[q] == ")") - (text[q] == "(")
                if depth == 0:
                    break
                q -= 1
            j = back_token(unit, q)
            if is_word(text, j):
                return word_before(text, j)[0] in ("if", "while", "for", "switch")
            if q < 0 or not CAST.fullmatch(text, q, i + 1):
                return False
            i = j
            continue
        if ch not in "*&<>":
            return False
        if ch == ">" and template_type_before(text, i, types):
            return False  # `std::array<int32, 2> ticks(o)` declares a local
        run = i
        while run > 0 and text[run - 1] == ch:
            run -= 1
        if i - run == 1 and ch in "&<":
            return True  # &&, <<
        j = back_token(unit, run)
        if text[j:j + 1] in (")", "]") or (is_word(text, j) and word_before(text, j)[0][0].isdigit()):
            return i == run or ch in "*&"  # a binary operator after a value; `>>` may close a template
        if ch in "<>" or text[j:j + 1] == ">":
            return False  # `std::vector<S> *ticks(`, a template argument list
        if is_word(text, j):
            return word_before(text, j)[0] in CALL_AFTER_WORDS  # `S* ticks(` declares
        i = j  # a unary `*` or `&`: place what it follows
    return False


def template_type_before(text, close, types):
    """Whether the `>` at `close` ends the argument list of a known or `std::` type: `std::array<int32, 2>`."""
    depth, i = 0, close
    while i >= 0 and close - i < 256:
        ch = text[i]
        if ch == ">":
            depth += 1
        elif ch == "<":
            depth -= 1
            if not depth:
                name = re.search(r"([A-Za-z_][\w:]*)\s*$", text[max(0, i - 128):i])
                return bool(name) and (name[1] in types or name[1].startswith("std::"))
        elif not (ch.isalnum() or ch in "_:, \t\n*&"):
            return False
        i -= 1
    return False


def generic_lambda_spans(unit):
    """(open, close) of each body of a generic lambda nothing calls: `auto l = [](auto x) {...};` with `l` never named
    again. Its body is compiled where it is written, but a template it calls is instantiated only if the lambda is.
    A lambda used any other way may be called, so it is not listed."""
    text, named, last = unit.text, [], {}
    for m in AUTO_PARAM.finditer(text):
        p = m.start()
        if text[p] != "(":
            depth = 0
            while p >= 0 and (depth or text[p] != "("):
                depth += (text[p] == ")") - (text[p] == "(") if text[p] in "()" else 0
                p -= 1
            if p < 0:
                continue
        j = back_token(unit, p)
        body = BODY_AFTER.match(text, matching_bracket(text, p, "(", ")") + 1)
        if body and j >= 0 and text[j] == "]":
            open_, close = body.end() - 1, matching_bracket(text, body.end() - 1, "{", "}")
            capture = text.rfind("[", 0, j)
            bound = re.search(r"\bauto\s+([A-Za-z_]\w*)\s*=\s*$", text[max(0, capture - 128):capture])
            if bound:
                named.append((open_, close, bound[1]))
    if named:
        last = {m[0]: m.start() for m in word_sites(text, {name for _, _, name in named}, min(end for _, end, _ in named))
                if text[m.start() - 1] != "."}
    return [(open_, close) for open_, close, name in named if last.get(name, -1) < close]


def generic_bodies(unit):
    """(open, close, name, head) of template and `auto`-parameter function bodies at any depth; head is the offset of
    the function name. A class template is one span named None: its methods are reached through member calls. Built
    once per unit; do not mutate."""
    if unit.generic is None:
        unit.generic = _generic_bodies(unit)
    return unit.generic


def _generic_bodies(unit):
    text, bodies = unit.text, {}
    for m in re.finditer(r"\btemplate\s*<", text):
        depth, i = 1, m.end()
        while i < len(text) and depth:
            depth += (text[i] == "<") - (text[i] == ">")
            i += 1
        params, j = 0, i
        while j < len(text) and (params or text[j] not in "{;"):
            params += (text[j] == "(") - (text[j] == ")")
            j += 1
        if j >= len(text) or text[j] != "{":
            continue
        head, close = text[i:j], matching_bracket(text, j, "{", "}")
        call = re.search(r"([A-Za-z_]\w*)\s*\(", head)
        if call and not SCOPE_TYPE.search(head[:call.start()]):
            bodies[j] = (j, close, call[1], i + call.start(1))
        else:
            bodies[j] = (j, close, None, None)
    for m in AUTO_PARAM.finditer(text):
        p = m.start()
        if text[p] != "(":
            depth = 0
            while p >= 0 and (depth or text[p] != "("):
                depth += (text[p] == ")") - (text[p] == "(") if text[p] in "()" else 0
                p -= 1
            if p < 0:
                continue
        body = BODY_AFTER.match(text, matching_bracket(text, p, "(", ")") + 1)
        j = back_token(unit, p)
        # A generic lambda is compiled where it is written, so only a named function counts.
        if body and is_word(text, j):
            word, w = word_before(text, j)
            bodies.setdefault(body.end() - 1, (body.end() - 1, matching_bracket(text, body.end() - 1, "{", "}"), word, w))
    return list(bodies.values())


PLAIN_CALL_TAIL = re.compile(r"\s*(?:<[^;{}()]*>)?\s*\(")


def called_bodies(unit, bodies):
    """Indexes of the generic bodies some code outside every uncalled one calls, and the names that are ambiguous:
    used other than as one generic definition and plain `name(` calls (a method call, another definition, a
    prototype). Uses inside a body with an ambiguous name cannot be placed."""
    text, heads, ambiguous = unit.text, {}, set()
    lambdas = span_index(merge_spans((start, end + 1) for start, end in generic_lambda_spans(unit)))
    for k, (_, _, name, head) in enumerate(bodies):
        if name in heads:
            ambiguous.add(name)
        elif name:
            heads[name] = k, head
    # One scan for all names: a file can have hundreds of templates. `around` holds the bodies open at the call.
    ready, waiting, around = [], {}, []
    ahead = sorted(range(len(bodies)), key=lambda k: bodies[k][0], reverse=True)
    for m in word_sites(text, heads):
        name, s = m[0], m.start()
        k, head = heads[name]
        if name in ambiguous or s == head:
            continue
        i = back_token(unit, s)
        plain = PLAIN_CALL_TAIL.match(text, m.end())
        if (not plain or (i >= 0 and text[i] in ".:>" and text[i - 1:i + 1] != ">>")
                or (is_word(text, i) and word_before(text, i)[0] not in EXPRESSION_WORDS)
                or BODY_AFTER.match(text, matching_bracket(text, plain.end() - 1, "(", ")") + 1)):
            ambiguous.add(name)
            continue
        if in_span(lambdas, s):
            continue
        while ahead and bodies[ahead[-1]][0] <= s:
            around.append(ahead.pop())
        around = [j for j in around if s <= bodies[j][1]]
        if not around:
            ready.append(k)
        call = [k, len(around)]
        for j in around:
            waiting.setdefault(j, []).append(call)
    called = set()
    while ready:
        k = ready.pop()
        if k in called or bodies[k][2] in ambiguous:
            continue
        called.add(k)
        for call in waiting.get(k, ()):
            call[1] -= 1
            if not call[1]:
                ready.append(call[0])
    return called, ambiguous


def prototype_heads(unit):
    """(name offset, PROTOTYPE match, attribute text) of each file-scope prototype. unit.text blanks attributes, so the
    source is searched, including the lines above the head: from the first `[[` to the last `]]`, which may span lines."""
    end = 0
    for offset, statement in unit.statements():
        head = statement.lstrip()
        start, previous, end = offset + len(statement) - len(head), end, offset + len(statement)
        if m := PROTOTYPE.fullmatch(head):
            source = '\n'.join(line for line in unit.source_text[previous:end].split('\n')
                               if not line.lstrip().startswith('#'))
            first, last = source.find('[['), source.rfind(']]')
            yield start + m.start('name'), m, source[first:last + 2] if -1 < first < last else ''


def head_is_extern(m):
    return m.string[m.start():m.start('type')].lstrip().startswith('extern')


def dll_attribute(attributes):
    """Whether `dll(...)` is one of the attributes of a `[[...]]` list: right after `[[` or a `,` of the list, not
    inside a string or another attribute's arguments."""
    text, depth = mask_literals(attributes), 0
    for i, ch in enumerate(text):
        depth += (ch == "(") - (ch == ")")
        if not depth and ch in "[," and DLL_ATTRIBUTE.match(text, i - (ch == "[")):
            return True
    return False


CONSTEXPR_BOOL = re.compile(r"\bconstexpr\s+bool\s+([A-Za-z_]\w*)\s*=\s*(true|false)\s*;")


def constexpr_arm_end(text, at, constants):
    at = skip_space(text, at, len(text))
    if IF_CONSTEXPR.match(text, at):
        return if_constexpr_arms(text, at, [], constants)
    return parse_flow_statement(text, at, len(text), flow=False)[0]


def if_constexpr_arms(text, at, arms, constants):
    """Append (start, end, live) for each arm of the `if constexpr` at `at` and return where the statement ends. live
    is None unless the condition is exactly `true`/`false`, optionally parenthesised, or a `constexpr bool` declared
    once with one of them; `!false`, `(true) && x` or `N == 1` are None."""
    m = IF_CONSTEXPR.match(text, at)
    close = matching_bracket(text, m.end() - 1, "(", ")")
    condition = text[m.end():close].strip()
    while condition[:1] == "(" and matching_bracket(condition, 0, "(", ")") == len(condition) - 1:
        condition = condition[1:-1].strip()
    live = {"true": True, "false": False}.get(constants.get(condition, condition))
    end = constexpr_arm_end(text, close + 1, constants)
    arms.append((close + 1, end, live))
    tail = skip_space(text, end, len(text))
    if re.match(r"else\b", text[tail:tail + 5]):
        stop = constexpr_arm_end(text, tail + 4, constants)
        arms.append((tail + 4, stop, None if live is None else not live))
        end = stop
    return end


def constexpr_arms(text):
    """(start, end, live) of every `if constexpr` arm in text; see if_constexpr_arms. A shared list: do not mutate."""
    return text_index(text, _constexpr_arms)


def _constexpr_arms(text):
    arms = []
    found = [(m[1], m[2], m.start()) for m in CONSTEXPR_BOOL.finditer(text)]
    names = Counter(name for name, _, _ in found)
    # A constant decides arms only from file or namespace scope, and never where a template parameter of its name
    # could be meant: `void a(){ constexpr bool K = false; }` says nothing about `template<bool K>`.
    outside = outside_functions(text, [at for _, _, at in found])
    parameters = {word for m in TEMPLATE_WORDS.finditer(text) for word in re.findall(r"\w+", m[1])} if outside else ()
    constants = {name: value for name, value, at in found
                 if names[name] == 1 and at in outside and name not in parameters}
    for m in IF_CONSTEXPR.finditer(text):
        if_constexpr_arms(text, m.start(), arms, constants)
    return arms


# What `template <` is followed by, up to the next angle bracket.
TEMPLATE_WORDS = re.compile(r"\btemplate\s*<(?=([^<>]*))")
CURLY = re.compile(r"[{}]")


def outside_functions(text, offsets):
    """The ones of the ascending `offsets` at which every open `{` is a namespace's (or there is none): file or
    namespace scope."""
    out, opened, start = set(), [], 0
    for at in offsets:
        for m in CURLY.finditer(text, start, at):
            if m[0] == "{":
                opened.append(m.start())
            elif opened:
                opened.pop()
        start = at
        if all(re.search(r"\bnamespace(?:\s+[\w:]+)?\s*$", text[max(0, i - 128):i]) for i in opened):
            out.add(at)
    return out


def discardable_spans(text):
    """Each `if constexpr` condition and each `false` arm (the else of `true` included). Any other arm is ordinary
    code: a never-defined prototype called there is rejected, as in the else of `sizeof(int32) == 8` and under
    `sizeof(T) == 4` in an instantiated template. A non-literal condition is checked on both arms, so the arm the
    compiler discards can get a false warning."""
    spans = [(m.start(), matching_bracket(text, m.end() - 1, "(", ")") + 1) for m in IF_CONSTEXPR.finditer(text)]
    return spans + [(start, end) for start, end, live in constexpr_arms(text) if live is False]


UNCHECKED_RULES = frozenset(("arity", "api-arity", "call-type", "type-literal"))


def unchecked_spans(unit, state):
    """span_index() of the code the compiler may never check: a discarded `if constexpr` arm, an unevaluated operand,
    a generic lambda, and a template or `auto`-parameter function without a call that surely instantiates it."""
    if 'unchecked_spans' not in state:
        text, bodies = unit.text, generic_bodies(unit)
        called = called_bodies(unit, bodies)[0] if bodies else ()
        state['unchecked_spans'] = span_index(merge_spans(
            unevaluated_spans(text) + [(start, end) for start, end, live in constexpr_arms(text) if live is False]
            + [(start, end) for k, (start, end, _, _) in enumerate(bodies) if k not in called]
            + [(fn.body, fn.stop) for fn in lambda_definitions(text, 0, len(text)) if fn.generic]))
    return state['unchecked_spans']


CLASS_HEAD = re.compile(r"\b(?:struct|class)\s+([A-Za-z_]\w*)[^;{}()]*\Z")


def uninstantiated_spans(unit, state):
    """span_index() of the template bodies surely nothing instantiates: as in unchecked_lines(), and a class template
    named nowhere else. The compiler looks up no member in them."""
    if 'uninstantiated_spans' not in state:
        text, bodies, spans, classes = unit.text, generic_bodies(unit), [], {}
        called, ambiguous = called_bodies(unit, bodies) if bodies else ((), ())
        for k, (start, end, name, _) in enumerate(bodies):
            if name:
                if name not in ambiguous and k not in called:
                    spans.append((start, end))
            elif head := CLASS_HEAD.search(text, max(0, start - 256), start):
                classes.setdefault(head[1], []).append((head.start(1), start, end))
        if classes:
            outside = {m[0] for m in word_sites(text, classes)
                       if not any(at <= m.start() <= end for at, _, end in classes[m[0]])}
            spans.extend((start, end) for name, found in classes.items() if len(found) == 1 and name not in outside
                         for _, start, end in found)
        state['uninstantiated_spans'] = span_index(merge_spans(spans))
    return state['uninstantiated_spans']


def unchecked_lines(unit):
    """(file, line) of each line wholly inside code the compiler parses without checking argument counts or
    types: an `if constexpr` arm that may be discarded, and a template or `auto`-parameter function nothing
    instantiates. Names, member access on non-class types and syntax are still checked there."""
    text = unit.text
    # Only a literal condition discards an arm; any other one is checked on both arms.
    spans = [(start, end) for start, end, live in constexpr_arms(text) if live is False]
    bodies = generic_bodies(unit)
    if bodies:
        called, ambiguous = called_bodies(unit, bodies)
        spans.extend((start, end) for k, (start, end, name, _) in enumerate(bodies)
                     if name and name not in ambiguous and k not in called)
    inside = Counter()
    for start, end in spans:
        for i in range(unit.line_of(start), unit.line_of(min(end, len(text)) - 1) + 1):
            line = unit.lines[i]
            first = unit.starts[i] + len(line) - len(line.lstrip())
            # The whole line must lie in the span: `if constexpr (true) { f(1, 2); } else { }` is checked.
            if line.strip() and start <= first and unit.starts[i] + len(line.rstrip()) <= end:
                inside[i] += 1
    if not inside:
        return set()
    lines = Counter(unit.at(i) for i in inside)
    # A line every flattened copy of which is unchecked; an include repeated outside the span stays checked.
    every = Counter(key for i in range(len(unit.lines)) if (key := unit.at(i)) in lines)
    return {key for key, count in lines.items() if every[key] == count}


def prototype_calls(unit, state):
    """(name, offset) of each evaluated call of a function whose only file-scope declarations are prototypes. The name
    counts only when every other occurrence is a plain call (plain_call), there is no out-of-line `X::f() { }` body or
    `decltype`, and each call inside a template or `auto`-parameter function is reached by plain calls. Anything
    else - a declaration, a definition, an address, a member, a macro, an attribute - drops the name."""
    api, heads, dropped = state["api"], {}, set(state.get("macros", ()))
    types = None
    for at, m, attributes in prototype_heads(unit):
        if m['type'] in NOT_A_TYPE or m['name'] in KEYWORDS or m['name'] in api:
            continue
        if types is None:
            types = semantic_types(unit) | {"auto"}
        params = m['params'].strip()
        # A parameter is a declaration or a bare type, never a value: `S s(x);` constructs a variable.
        typed = params in ('', 'void') or all(
            PARAM_DECL.match(part) or ((bare := UNNAMED_PARAM.fullmatch(part))
                                       and (bare['type'] in types or bare['type'].startswith('std::')))
            for part in split_params(params))
        if not typed or attributes:
            dropped.add(m['name'])
        heads[at] = m['name']
    names = set(heads.values()) - dropped
    text = unit.text
    # An out-of-line body resolves names in a scope this cannot see; decltype names calls it never evaluates.
    if not names or re.search(r"\bdecltype\b", text) or any(
            BODY_AFTER.match(text, matching_bracket(text, m.end() - 1, "(", ")") + 1) for m in OUT_OF_LINE.finditer(text)):
        return []
    scopes = brace_scopes(text)
    opens = [s[0] for s in scopes]
    discarded = span_index(merge_spans(discardable_spans(text)))
    uses, shadows = [], {}
    for m in word_sites(text, names):
        name, start = m[0], m.start()
        if start in heads or name in dropped:
            continue
        if (not unit.lines[unit.line_of(start)].startswith('#') and not in_span(discarded, start)
                and plain_call(unit, start, m.end(), scopes, opens, types)):
            uses.append((name, start))
        elif (text[(j := back_token(unit, start)):j + 1] == ">" and template_type_before(text, j, types)
              and (block := max((s for s in scopes if s[0] < start < s[1] and s[2] == "block"),
                                key=lambda s: s[0], default=None))):
            # `std::array<int32, 2> ticks(o);` declares a local: it hides the prototype in its own block only.
            shadows.setdefault(name, []).append((block[0], block[1]))
        else:
            dropped.add(name)
    uses = [(name, start) for name, start in uses if name not in dropped
            and not any(a < start < b for a, b in shadows.get(name, ()))]
    if not uses:
        return []
    bodies = generic_bodies(unit)
    if bodies and re.search(r"\b(?:sizeof|alignof|typeid)\b|\bnoexcept\s*\(", text):
        # A generic call in an unevaluated operand is not an instantiation. Narrowing this to operands that name a
        # generic function adds hundreds of fragment warnings on real files, so it stays file-wide.
        return []
    called, ambiguous = called_bodies(unit, bodies) if bodies else (set(), set())
    out = []
    for name, start in uses:
        around = [(k, body) for k, body in enumerate(bodies) if body[0] <= start <= body[1]]
        if any(body[2] is None or body[2] in ambiguous for _, body in around):
            dropped.add(name)
        if name not in dropped and all(k in called for k, _ in around):
            out.append((name, start))
    return [(name, start) for name, start in out if name not in dropped]


# Lower-case values the language itself provides: `h == null` compiles (rt_ui ffi_probe.em).
VALUE_WORDS = frozenset(("null",))
ENTRY_POINT = re.compile(r"(?<![\w:.])main\s*\([^()]*\)\s*\{")
DECLARATOR_SHAPE = re.compile(r"(?<![\w.>:])([A-Za-z_][\w:]*)(?:\s*<[^;{}()]*>)?[\s*&]+([A-Za-z_]\w*)\s*(?=[=;,)\[{(:])")
BRACKET_BINDING = re.compile(r"\bauto\s*[&*]*\s*\[([^\]]*)\]")
ANY_ENUM_BODY = re.compile(r"\benum\s+(?:(?:class|struct)\s+)?(?:[\w:]+\s*)?(?::\s*[\w:]+\s*)?\{([^}]*)\}")


def unknown_value_scope(unit, state, known):
    """Extra names that may be in scope for a lower-case value, or None when no lower-case name can be judged: a
    `using namespace` or an `import` may supply any of them. The rest is every member of every type, so an
    implicit `this->` member is never an unknown name, and every host type the API catalog knows."""
    if re.search(r"\busing\s+namespace\b|^[ \t]*import\b", unit.text, re.M) or not ENTRY_POINT.search(unit.text):
        return None  # a file without `main` is a fragment: its globals may live in the file that includes it
    members = tables(unit, state)["members"]
    extra = set().union(*members.values()) if members else set()
    extra.update(VALUE_WORDS)
    extra.update(state.get("macros", ()))
    try:
        catalog_members, results = _api_load_members()
    except (ImportError, ValueError):
        return None
    extra.update(key.split(".")[0] for key in catalog_members)
    extra.update(value.split("<")[0] for value in results.values())
    # Any declarator shape declared_names does not parse: a condition `if (int32 v = f())`, `auto [a, b] = ...`.
    for m in DECLARATOR_SHAPE.finditer(unit.text):
        if m[1] not in EXPRESSION_WORDS and m[1] not in ("goto", "using", "namespace"):
            extra.add(m[2])
    for m in BRACKET_BINDING.finditer(unit.text):
        extra.update(IDENT.findall(m[1]))
    # Every enumerator, scoped or not: `using enum Mode;` brings `enum class` ones into scope.
    for m in ANY_ENUM_BODY.finditer(unit.text):
        extra.update(part.split('=')[0].strip() for part in m[1].split(','))
    return extra


def bracket_openers(text):
    """Closer offset -> opener offset: BracketPairs read the other way."""
    pairs = text_index(text, BracketPairs)
    return {close: at for at, close in zip(pairs.opens, pairs.closes) if close >= 0}


BACKWARD_MAX = 2000


def enclosing(text, i):
    """Offset of the innermost `(`, `[` or `{` still open at `i`, or of a `;` before it; -1 at the start of the text
    and None when neither is near."""
    openers, stop = text_index(text, bracket_openers), i - BACKWARD_MAX
    while i >= 0:
        ch = text[i]
        if ch in CLOSE:
            opener = openers.get(i)
            if opener is None:
                return None
            stop -= i - opener
            i = opener - 1
        elif ch in OPEN or ch == ';':
            return i
        elif i < stop:
            return None
        else:
            i -= 1
    return -1


def angle_open(text, close):
    """Offset of the `<` that the `>` at `close` ends as a template argument list, or -1 when it reads as an operator."""
    depth = 0
    for i in range(close, max(-1, close - BACKWARD_MAX), -1):
        ch = text[i]
        if ch in ';{}=' or ch == '>' and text[i - 1:i] == '-':
            return -1
        depth += (ch == '>') - (ch == '<')
        if not depth:
            return i
    return -1


def name_role(unit, at, size):
    """What the identifier at [at, at + size) is to the scope it stands in, from its surroundings alone:

    - 'member': somebody else's name (`x.n`, `p->n`, `ns::n`);
    - 'label': `goto n` or `n:`;
    - 'use': an operand, an argument, a plain capture, an assignment target;
    - 'binding': a declarator, a parameter, a structured binding, an init-capture - or any position that might be one.

    The rules that report a name as undefined, hidden or ambiguous share this answer, so a declaration form they do not
    model silences them instead of being read as a use."""
    text = unit.text
    j = back_token(unit, at)
    if j < 0:
        return 'use'
    before, k = text[j], skip_space(text, at + size, len(text))
    after = text[k:k + 2]
    if text[j - 1:j + 1] in ('->', '::'):
        return 'member'
    if before == '.':
        return 'binding' if text[j - 2:j + 1] == '...' else 'member'
    if after[:1] == ':' and after != '::' and (before in ';{}' or before == ':'):
        return 'label'
    if is_word(text, j):
        word = word_before(text, j)[0]
        if word == 'goto':
            return 'label'
        return 'use' if word in EXPRESSION_WORDS or word[0].isdigit() else 'binding'
    assigned = after[:1] == '=' and after != '=='
    if before in '*&':
        while j >= 0 and text[j] in '*&':
            j = back_token(unit, j)
        before = text[j] if j >= 0 else ';'
        if before == ':' and text[j - 1:j] == ':':
            return 'binding'  # `int32 (S::*n)(int32)`
        if before == '(' and POINTER_DECLARATOR_TAIL.match(text, at + size):
            return 'binding'  # `int32 (*n)(int32)`, `int32 (&n)[4]`
        if is_word(text, j):
            return typed_name_role(unit, j, assigned)
        if before not in '>),[':
            return 'use'
    if before == '>':
        opener = angle_open(text, j)
        return 'binding' if opener > 0 and is_word(text, back_token(unit, opener)) else 'use'
    if before == ')':
        opener = text_index(text, bracket_openers).get(j)
        if opener is None:
            return 'binding'
        i = back_token(unit, opener)
        # `decltype(a) n` and a tuple type `(int32, bool) n` at a statement start; else a cast or a control head.
        return 'binding' if i < 0 or text[i] in ';{}' or (
            is_word(text, i) and word_before(text, i)[0] == 'decltype') else 'use'
    if before == '}':
        opener = text_index(text, bracket_openers).get(j)
        return 'binding' if opener is None or TYPE_BLOCK_HEAD.search(text, max(0, opener - 256), opener) else 'use'
    if before == ',':
        opener = enclosing(text, j - 1)
        if opener is None or opener < 0 or text[opener] == ';':
            return 'binding'  # a further declarator; a comma expression is not worth telling apart
        if text[opener] == '{':
            return brace_name_role(unit, opener, at)
        i, before = back_token(unit, opener), text[opener]
        if before == '(':
            return 'binding' if is_word(text, i) and word_before(text, i)[0] in ('auto', 'for') else 'use'
    if before == '(':
        return 'binding' if is_word(text, i := back_token(unit, j)) and word_before(text, i)[0] == 'auto' else 'use'
    if before == '[':
        opener = j if text[j] == '[' else opener
        i = back_token(unit, opener)
        while i >= 0 and text[i] in '*&':
            i = back_token(unit, i)
        word = word_before(text, i)[0] if is_word(text, i) else ''
        if word == 'auto':
            return 'binding'
        # `[n = k]` in a lambda introducer binds n; `[n]` captures it and `a[n]` indexes with it.
        return 'binding' if assigned and (not word and text[i:i + 1] not in (')', ']') or word == 'return') else 'use'
    return 'use'


def name_sites(text, start, end):
    """name -> its offsets in [start, end), from one walk."""
    sites = {}
    for m in IDENT.finditer(text, start, end):
        sites.setdefault(m[0], []).append(m.start())
    return sites


POINTER_DECLARATOR_TAIL = re.compile(r"\s*(?:\[[^\]]*\]\s*)*\)\s*[(\[]")
# The head of the block that ends at the match: `struct {`, `enum Mode : uint8 {`, `struct D : B {`.
TYPE_BLOCK_HEAD = re.compile(r"\b(?:struct|class|union|enum)\b[^;{}()]*\Z")


def typed_name_role(unit, j, assigned):
    """The role of `n` in `T* n` / `a * n`, whose left operand ends at `j`: a declaration at a statement start, after
    another word (`const T& n`) or as a parameter of something that is itself declared; a product elsewhere."""
    text = unit.text
    word, start = word_before(text, j)
    if word in EXPRESSION_WORDS or word[0].isdigit():
        return 'use'
    i = back_token(unit, start)
    while text[max(0, i - 1):i + 1] == '::' and is_word(text, i := back_token(unit, i - 1)):
        i = back_token(unit, word_before(text, i)[1])
    if i < 0 or text[i] in ';{}':
        return 'binding'
    if is_word(text, i):
        return 'use' if word_before(text, i)[0] in EXPRESSION_WORDS else 'binding'
    if text[i] not in '(,':
        return 'binding' if text[i] == ':' and word_before(text, back_token(unit, i))[0] in ACCESS_WORDS else 'use'
    if assigned:
        return 'binding'
    opener = i if text[i] == '(' else enclosing(text, i - 1)
    if opener is None or opener < 0 or text[opener] in ';{':
        return 'binding'
    i = back_token(unit, opener)
    if not is_word(text, i):
        return 'binding' if i >= 0 and text[i] in ')]>' else 'use'
    word, start = word_before(text, i)
    return 'binding' if word in ('for', 'catch') or (
        word not in CONTROL_WORDS and name_role(unit, start, len(word)) == 'binding') else 'use'


ACCESS_WORDS = frozenset(('public', 'protected', 'private'))


def brace_name_role(unit, opener, at):
    """The role of `n` after a comma directly inside a `{`: an element of `= {a, n}` or `T{a, n}`, else a further
    declarator (`{ int32 a, n;`) or an enumerator."""
    text = unit.text
    i = back_token(unit, opener)
    if i >= 0 and text[i] in '=(,[{>':
        return 'use'
    if i < 0 or not is_word(text, i) or word_before(text, i)[0] in BLOCK_HEAD_WORDS:
        return 'binding'
    return 'binding' if TYPE_BLOCK_HEAD.search(text, max(0, opener - 256), opener) or STMT_DECL.match(
        text, opener + 1, at) or NAMESPACE_TAIL.search(text, max(0, opener - 256), opener) else 'use'


NAMESPACE_TAIL = re.compile(r"\bnamespace\s+[\w:]+\s*\Z")


def unknown_values(unit, candidates):
    """The candidate names no occurrence anywhere in the unit might declare, from one walk of the text."""
    bound = set()
    for m in IDENT.finditer(unit.text):
        if m[0] in candidates and m[0] not in bound and name_role(unit, m.start(), len(m[0])) == 'binding':
            bound.add(m[0])
    return candidates - bound


def expression_use(text, at, size):
    """Whether the name at [at, at + size) is read as a value: an operand, an argument, an initializer or a bare
    statement, not a declarator (`T name`, `T* name`), a type (`name x`, `name<`, `name::`), a label or a designator."""
    j = at - 1
    while j >= 0 and text[j] in " \t\n":
        j -= 1
    before = text[j] if j >= 0 else ";"
    if before.isalnum() or before == "_":
        word = re.search(r"[A-Za-z_]\w*$", text[max(0, j - 63):j + 1])
        if not word or word[0] not in EXPRESSION_WORDS or word[0] in ("new", "in"):
            return False
    elif before in ">]:." or (before in "*&" and re.search(r"[\w>]\s*[*&]+$", text[max(0, j - 63):j + 1])):
        return False
    k = at + size
    while k < len(text) and text[k] in " \t\n":
        k += 1
    after = text[k:k + 2]
    if not after or after[0].isalnum() or after[0] in "_<>{:" or (after[0] in "*&" and re.match(
            r"[*&]+\s*[A-Za-z_]", text[k:k + 64])):
        return False
    return True


METHOD_TAIL = re.compile(r"\)\s*(?:const\s*)?$")


CALL_PAREN = re.compile(r"\s*\(")


def method_prototype_calls(unit, state):
    """(`S::m`, offset, prototype offset) of each call of a method an in-class prototype declares and nothing defines:
    `s.m()` with `s` declared once as `S` in the calling function, or `m()` / `this->m()` in an inline method of S. The
    compiler rejects one from anywhere, even an uncalled function. A type with a base, a derived type, a class template, a static,
    virtual or overloaded name, any `S::m` or a macro of the name drops it."""
    text, macros = unit.text, set(state.get("macros", ()))
    counts = type_definition_counts(text)
    specialised = set(re.findall(r"\b(?:struct|class)\s+([A-Za-z_]\w*)\s*<", text))
    candidates = {}
    for offset, statement in unit.statements():
        head = statement.lstrip()
        template = TEMPLATE_HEAD.match(head)
        kind = TYPE_BODY.match(head[template.end():].lstrip() if template else head)
        if not kind or counts[kind[1]] != 1 or template and (not template[1].strip() or kind[1] in specialised):
            continue
        owner, at = kind[1], offset + len(statement) - len(head)
        protos, defined = {}, set()
        body = kind.string[kind.end():-1]
        body_at = at + len(head) - len(kind.string) + kind.end()
        for part_at, part in split_statements(body):
            declared_at = body_at + part_at + len(part) - len(part.lstrip())
            part = ACCESS_LABEL.sub("", part.strip())
            name, params = head_params(part)
            if name is None:
                continue
            if part.endswith("}") or "=" in part[part.index("(") + len(params) + 1:]:
                defined.add(name)
            elif (METHOD_TAIL.search(part) and not re.match(r"(?:virtual|friend|template)\b", part)
                  and name not in (owner, "operator")):
                protos.setdefault(name, []).append(declared_at)
        for name, parts in protos.items():
            # A `using B::m;` could bring a base's definitions into the overload set.
            if (len(parts) == 1 and name not in defined and name not in macros
                    and not re.search(rf"\busing\b[^;]*::\s*{name}\s*;", body)
                    and not defined_out_of_line(text, owner, name)):
                candidates.setdefault(name, []).append((owner, at, at + len(head), bool(template), parts[0]))
    if not candidates:
        return []
    bodies = tables(unit, state)["bodies"]
    starts = [body[3] for body in bodies]
    generic = generic_bodies(unit)
    skipped = span_index(merge_spans(discardable_spans(text) + [(start, end) for start, end, _, _ in generic]
                                     + unevaluated_spans(text)))
    scopes, out = {}, []
    for m in word_sites(text, candidates):
        name, at = m[0], m.start()
        if not CALL_PAREN.match(text, m.end()) or unit.lines[unit.line_of(at)].startswith("#") or in_span(skipped, at):
            continue
        k = bisect.bisect_right(starts, at) - 1
        while k >= 0 and bodies[k][4] < at:
            k -= 1
        if k < 0:
            continue
        _, fn, head, start, end = bodies[k]
        j = at - 1
        while j >= 0 and text[j] in " \t\n":
            j -= 1
        receiver = qualifier = None
        if text[j] == "." or text[j - 1:j + 1] == "->":
            before = text[max(0, j - 128):j - (text[j] == ">")].rstrip()
            recv = re.search(r"(?<![\w.>:])([A-Za-z_]\w*)$", before)
            if not recv:
                continue
            receiver = recv[1]
        elif text[j - 1:j + 1] == "::":
            # `S::m()`: only a plain owner name, not `N::S::m()` or `S<T>::m()`.
            qual = re.search(r"(?<![\w:>])([A-Za-z_]\w*)\s*$", text[max(0, j - 129):j - 1])
            if not qual:
                continue
            qualifier = qual[1]
        elif text[j] in "])":
            continue
        if k not in scopes:
            scopes[k] = scope_types(text[head:end])
        scope = scopes[k]
        for owner, open_, close, template, declared_at in candidates[name]:
            inside = open_ <= head < close
            if qualifier is not None:
                if qualifier == owner and not template and qualifier not in scope:
                    out.append((f"{owner}::{name}", at, declared_at))
            elif receiver == "this" or receiver is None:
                # An inline method of the owner; a local or parameter of the same name would be what is called. A
                # class template's inline method is compiled only when instantiated.
                if inside and not template and name not in scope and not re.search(rf"\b{name}\s*=", text[head:end]):
                    out.append((f"{owner}::{name}", at, declared_at))
            elif not lambda_shadows(text, state, receiver, at, receiver=True) and len(kinds := scope.get(
                    receiver, ())) == 1:
                kind = "".join(next(iter(kinds)).split())
                if kind == owner and not template or template and re.fullmatch(rf"{owner}<[^<>]*>", kind):
                    out.append((f"{kind}::{name}", at, declared_at))
    return out


QUALIFIER = re.compile(r"(?<![\w:])([A-Za-z_]\w*)(?=\s*(?:<|::))")


def _qualifiers(text):
    """name -> the offsets where it stands before a `::` or a `<`."""
    found = {}
    for m in QUALIFIER.finditer(text):
        found.setdefault(m[1], []).append(m.start())
    return found


def defined_out_of_line(text, owner, name):
    """Whether `owner::name` (or `owner<...>::name`) appears anywhere but as a call `owner::name(...)`: an out-of-line
    body, a declaration with a body after it, an address."""
    qualified, end = re.compile(rf"{owner}\s*(?:<[^;{{}}()]*>)?\s*::\s*{name}(?!\w)"), 0
    for at in text_index(text, _qualifiers).get(owner, ()):
        m = qualified.match(text, at) if at >= end else None
        if not m:
            continue
        end = m.end()
        after = skip_space(text, end, len(text))
        if text[after:after + 1] != "(":
            return True
        close = matching_bracket(text, after, "(", ")")
        if BODY_AFTER.match(text, close + 1) or re.match(r"\s*:(?!:)", text[close + 1:close + 3]):
            return True
        before = text[max(0, m.start() - 64):m.start()].rstrip()
        if re.search(r"[\w>*&]$", before) and not re.search(r"\b(?:return|else|case|throw)$", before):
            return True  # `int32 S::m() const;` or `int32 S::m() try {`: a declarator, never a call
    return False


def unevaluated_spans(text):
    """(start, end) of each unevaluated operand: `sizeof(...)`, `sizeof...(...)`, `alignof`, `typeid`, `decltype`,
    `noexcept(...)`. A call written there needs no definition."""
    return [(m.end() - 1, matching_bracket(text, m.end() - 1, "(", ")"))
            for m in re.finditer(r"\b(?:sizeof\s*(?:\.\.\.)?|alignof|typeid|decltype|noexcept)\s*\(", text)]


def rule_undeclared(unit, state):
    """Check calls, UPPER_SNAKE names and bare address arguments, not arbitrary lower-case variables. This rule checks
    closure-wide name presence, not scope, target kind (function vs. data), or callback signature."""
    if not state["api"] or state.get("bundle_errors"):
        return []  # Without the host catalog or the full include closure, a missing name proves nothing.
    known = state["known"] | state["api"]
    # A `[[dll(...)]]` extern is bound by the host. A plain extern compiles until a use needs its definition, which
    # fails at link time with "missing function or unregistered native": advisory at each use, as for a
    # prototype, and nothing on the declaration. An extern with any other attribute stays unknown, as in 0.1.x.
    externs, prototype_at = {}, {}
    for at, m, attributes in prototype_heads(unit):
        prototype_at.setdefault(m['name'], at)
        if head_is_extern(m):
            if dll_attribute(attributes):
                known.add(m['name'])
            elif not attributes:
                externs.setdefault(m['name'], set()).add(at)
    method_heads = {decl.start('name') for decl in ACCESS_METHOD.finditer(unit.text)}
    seen = {}
    if externs:
        # A use the compiler never evaluates needs no definition, as for a prototype: a discarded
        # `if constexpr` arm, a template nothing instantiates, an unevaluated operand.
        generic = generic_bodies(unit)
        called, ambiguous = called_bodies(unit, generic) if generic else (set(), set())
        unevaluated = span_index(merge_spans(
            discardable_spans(unit.text) + unevaluated_spans(unit.text)
            + [(a, b) for k, (a, b, name, _) in enumerate(generic) if name and name not in ambiguous
               and k not in called]))

    def report(i, name, is_call, start, value=False, more=0):
        if name in KEYWORDS or name in known or start in method_heads or unit.lines[i].startswith("#"):
            return
        if start in externs.get(name, ()) or name in externs and in_span(unevaluated, start):
            return
        # Literal masking glues `U"a"` into U000; name only what was written.
        name = next((name[:k] for k in range(1, len(name)) if unit.in_literal(start + k)), name)
        file, at = unit.at(i)
        key = file, at, name
        if key not in seen:
            if name in externs:
                seen[key] = never_defined(unit, f"function '{name}'", file, at, min(externs[name]))
            else:
                what = f"undefined function '{name}'" if is_call else f"undefined symbol '{name}'"
                # An unknown lower-case value stays advisory, once per file: declarator recognition cannot be proven
                # complete, and one missing global can be used hundreds of times.
                what += f" ({more} more use{'s' * (more > 1)} in this file)" if more else ""
                seen[key] = Finding("undeclared", file, at, what, offsets=[], advisory=value)
                if value:
                    seen[key].unknown_value = name
        elif not value and seen[key].unknown_value:
            seen[key].advisory, seen[key].unknown_value = False, None
        # Uses on one mapped line can fall on opposite sides of an import.
        seen[key].offsets.append(start)

    lowercase = unknown_value_scope(unit, state, known)
    values = []
    for i, found in enumerate(unit.line_uses()):
        for name, offset, is_call in decode_uses(found):
            if is_call or UPPER.fullmatch(name):
                report(i, name, is_call, unit.starts[i] + offset)
            elif lowercase is not None and name[0].islower() and name not in lowercase and name not in known and (
                    expression_use(unit.text, unit.starts[i] + offset, len(name))):
                values.append((i, name, unit.starts[i] + offset))
    if values:
        unknown, first = unknown_values(unit, {name for _, name, _ in values}), {}
        for i, name, start in values:
            if name in unknown:
                first.setdefault((unit.at(i)[0], name), []).append((i, start))
        for (_, name), ((i, start), *more) in first.items():
            report(i, name, False, start, value=True, more=len(more))
    for m in ADDRESS_ARG.finditer(unit.text):
        report(unit.line_of(m.start(1)), m.group(1), False, m.start(1))
    if externs:
        # A plain extern named without a call - `&ticks`, `::ticks()`, `run(ticks)` - still needs its definition.
        text = unit.text
        for m in word_sites(text, externs):
            if text[max(0, m.start() - 1)] in ".>":
                continue
            before = text[max(0, m.start() - 64):m.start()].rstrip()
            after = text[m.end():m.end() + 64].lstrip()
            if (before.endswith("&") and not before.endswith("&&")) or (
                    before.endswith("::") and not re.search(r"[\w>]\s*::$", before)) or (
                    before[-1:] in "(," and after[:1] in "),"):
                report(unit.line_of(m.start()), m[0], False, m.start())
    for name, start in prototype_calls(unit, state):
        file, at = unit.at(unit.line_of(start))
        # Always a warning: the host may register a native the inventory lacks. A 0.1.x finding on the line wins.
        if (file, at, name) not in seen:
            seen[file, at, name] = never_defined(unit, f"function '{name}'", file, at, prototype_at[name])
        seen[file, at, name].offsets.append(start)
    for name, start, declared in method_prototype_calls(unit, state):
        file, at = unit.at(unit.line_of(start))
        if (file, at, name) not in seen:
            seen[file, at, name] = never_defined(unit, f"method '{name}'", file, at, declared)
        seen[file, at, name].offsets.append(start)
    return list(seen.values())


def never_defined(unit, what, file, line, declared):
    """The advisory for a call of a function or method nothing defines, naming where it is declared."""
    where = "%s:%s" % unit.at(unit.line_of(declared))
    return Finding("undeclared", file, line, f"{what} is declared at {where} but never defined", offsets=[],
                   advisory=True, hint="write its body, or register it with the host under this exact signature")


def template_params(head):
    """The template's parameter names, and the names of its function's parameters whose type mentions one - the values
    that make a call DEPENDENT, which is the other half of the diagnostic's wording."""
    m = TEMPLATE_HEAD.match(head)
    if not m:
        return set()
    types = set()
    for part in m.group(1).split(','):
        if words := list(identifiers(part)):
            types.add(words[-1][0])
    rest = head[m.end():]
    if "(" not in rest:
        return types
    args = rest[rest.index("(") + 1:]
    names = set(types)
    for part in args[:paren_end(args, 0)].split(","):
        words = [word[0] for word in identifiers(part)]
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
        if any(word[0] in deps for word in identifiers(args, 0, paren_end(args, 0))):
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
        names = {word[0] for word in identifiers(text)}
        for name in sorted(names - KEYWORDS - deps - declared_inside(text)):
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
    """(name, kind, key) of a file-scope statement - func / proto / const / var / type / alias / delegate - or (None,
    None, None). A function's or prototype's key carries its parameter types, so an overload is a different
    declaration; everything else is keyed by name alone, because Enma has one of each."""
    for pattern, kind in ((TYPE_DECL, "type"), (USING_DECL, "alias"), (DELEGATE_DECL, "delegate")):
        m = pattern.match(head)
        if m:
            return m.group(1), kind, m.group(1)
    if m := TUPLE_DECL.match(head):
        close = paren_end(head, m.end())
        key = m[1], signature_types(head[m.end():close])
        return m[1], "func" if trailing_return(head[close + 1:]) is None else "proto", key
    if pointer := POINTER_FIELD.match(head):
        return pointer[1], "var", pointer[1]
    m = DECL.match(head)
    if not m or m.group(1) in KEYWORDS:
        return None, None, None
    name = m.group(1)
    if FUNC_DEF.match(head):
        params = head[head.index("(") + 1:]
        close = paren_end(params, 0)
        key = name, signature_types(params[:close])
        if "{" in head and head.index("(") < head.index("{"):
            return name, "func", key
        if trailing_return(params[close + 1:]) is not None:
            return name, "proto", key
    return name, "const" if head.startswith("const") else "var", name


def trailing_return(tail):
    """The type after `->` in what follows a parameter list, "" without one, None when it is no prototype's tail."""
    if m := NOEXCEPT.match(tail):
        tail = tail[paren_end(tail, m.end()) + 1:] if m[1] else tail[m.end():]
    tail = tail.strip()
    return tail[2:].strip() if tail.startswith("->") else None if tail else ""


NOEXCEPT = re.compile(r"\s*noexcept\b\s*(\()?")
CONSTRUCTOR_ARG = re.compile(r"\s*(?:[-+!~&\d\"']|\.\d|(?:true|false|nullptr)\b)")


def alias_expander(statements):
    """A function writing out the unit's aliases in a type spelled without spaces: `a` -> `int32` after
    `using a = int32;`. None when the type names an alias declared as two things, in two namespaces for example, or
    is too long to write out."""
    names = {}

    def expand(target):
        parts = IDENT.split(target)
        for word, text in zip(IDENT.findall(target), parts[1:]):
            word = names.get(word, word)
            if word is None or len(parts[0]) > 1000:
                return None
            parts[0] += word + text
        return parts[0]
    for _, head, _ in statements:
        if m := ALIAS_HEAD.match(head):
            target = expand("".join(m[2].split()))
            names[m[1]] = target if names.get(m[1], target) == target else None
    return expand


ALIAS_HEAD = re.compile(r"using\s+([A-Za-z_]\w*)\s*=(.*)\Z", re.S)


TYPE_TOKEN = re.compile(r"(?:::)?[A-Za-z_]\w*(?:::[A-Za-z_]\w*)*|\S")
PLAIN_TYPES = NUMERIC | {"void", "const"}


def const_first(tokens):
    """The TYPE_TOKENs of a type with a `const` behind a type name moved before it: `w_t const*` is `const w_t*`. The
    one behind a `*` stays."""
    out = []
    for token in tokens:
        if token != "const" or not out or out[-1] != ">" and not IDENT.search(out[-1]):
            out.append(token)
            continue
        at, depth = len(out) - 1, 0
        while at > 0:
            depth += (out[at] == ">") - (out[at] == "<")
            if not depth and out[at] != "<":
                break
            at -= 1
        if out[at] != "const" and out[at - 1:at] != ["const"]:
            out.insert(at, "const")
    return out


def signature_types(params):
    """param_types() for telling two functions apart: `w_t const*` is `const w_t*`, and the `const` of the parameter
    itself (`const int64 n`, `w_t* const p`) is no part of the signature."""
    if "const" not in params:
        return param_types(params)
    types = []
    for part in split_params(params):
        tokens = TYPE_TOKEN.findall(part.split("=")[0])
        if not tokens:
            continue
        if IDENT.fullmatch(tokens[-1]) and tokens[-1] not in KEYWORDS and set(tokens[:-1]) - {"const"}:
            tokens.pop()
        tokens = const_first(tokens)
        if tokens[-1] == "const":
            tokens.pop()
        elif tokens[0] == "const" and (tokens[-1] == ">" or IDENT.search(tokens[-1])):
            tokens.pop(0)
        types.append("".join(tokens))
    return tuple(types)


def function_head(head, name):
    """(return type as written or None, parameter text) of a function's or prototype's head."""
    m = TUPLE_DECL.match(head)
    at = m.end() if m else head.index("(") + 1
    close, body = paren_end(head, at), head.find("{", at)
    returns = trailing_return(head[close + 1:len(head) if body < 0 else body])
    if returns == "":
        returns = " ".join(word for word in head[:at - 1].rstrip()[:-len(name)].split()
                           if word not in FUNCTION_MODIFIERS | {"extern"})
    return returns, head[at:close]


def return_type(text, path, declared, imported):
    """(the tokens of a return type with each name looked up from namespace `path`, whether every name is known, so
    that other tokens mean another type). `declared` holds the type names, qualified, declared above it."""
    tokens, sure = [], text is not None
    for token in TYPE_TOKEN.findall(text or ""):
        if IDENT.search(token) and token not in PLAIN_TYPES:
            scopes = [()] if token.startswith("::") else [path[:k] for k in range(len(path), -1, -1)]
            name = tuple(token.lstrip(":").split("::"))
            found = next((scope + name for scope in scopes if scope + name in declared), None)
            if found:
                token = "::" + "::".join(found)
            # `std::size_t` may be another name of `uint64`.
            sure = sure and name[-1] not in imported and (
                found is not None or name[0] == "std" and not name[-1].endswith("_t"))
        tokens.append(token)
    return const_first(tokens), sure


def redeclared_what(name, kind, detail, first):
    """The message for a second declaration of one name, kind and scope, or None when it may be repeated."""
    file, at, _, said = first
    if kind == "proto":
        (returns, sure), (returned, known) = detail[0], said[0]
        if returns != returned:
            return (f"`{name}` is already declared at {file}:{at} with the same parameter types, so this declaration "
                    f"redeclares it" if sure and known else None)
        return (f"default argument of `{name}` is specified again (first declared at {file}:{at})"
                if detail[1] and said[1] else None)
    if isinstance(detail, tuple) and isinstance(said, tuple) and None in detail + said:
        return None  # an alias that could not be written out
    if kind == "type":
        if "" in (detail, said) and not isinstance(detail or said, tuple):
            return None  # a forward declaration beside another one or the definition
        return None if detail and detail == said else (
            f"redefinition of struct/class '{name}' (first declared at {file}:{at})")
    if kind == "func":
        return (f"`{name}` is already declared at {file}:{at} with the same parameter types, so this declaration "
                f"redeclares it")
    return f"redefinition of {name} (first declared at {file}:{at})"


def rule_redeclared(unit, state):
    """One name declared twice at file scope or in one namespace: two function definitions with the same parameter
    types (Enma's "is already declared at ... with the same parameter types"), or two consts / types / globals of one
    name ("redefinition of a constant"). A forward declaration, a prototype or a delegate may repeat, as may an alias
    that says the same; a prototype may not change its return type or give its default arguments again. An
    overload differs in its parameter types and does not count; templates are skipped, since telling two
    instantiations apart needs a compiler. A reopened namespace is one scope: its blocks are not declarations, but the
    same definition in two of them is."""
    out, seen, plain, variables = [], {}, {}, set()
    statements = list(namespace_statements(unit.text))
    for offset, head, path in statements:
        name = uninitialized_variable(head)
        if name:
            variables.add(name)
        elif (body := DEFINED_TYPE.match(head)) and head.endswith("}"):
            name = f"struct/class '{body[1]}'"
        if name:
            index = unit.line_of(offset)
            file, at = unit.at(index)
            # Only a second expansion of one source line (an unguarded include) into the same namespace.
            if plain.setdefault((file, at, name, path), index) != index:
                out.append(Finding("redeclared", file, at, f"redefinition of {name} (first declared at {file}:{at})"))
    expand, declared, aliases, imported, differing = alias_expander(statements), set(), set(), set(), set()
    host, hosted, defined = _PERCEPTION_API_TYPES - state.get("allowed", set()), set(), {}

    def returned(text, path):
        # Unlike a plain return type, `(id_t, bool)` is not `(int64, bool)` after `using id_t = int64;`.
        if text and text.startswith("("):
            return return_type(text, path, declared | aliases, imported)
        return return_type(text and expand(text), path, declared, imported)
    for offset, head, path in statements:
        if head.startswith("template") or NAMESPACE_HEAD.match(head):
            continue
        if head.startswith("using") and (using := USING_NAME.match(head + ";")):
            imported.add(using[1])
        name, kind, key = declaration_kind(head)
        if name in host and not path:
            alias = ALIAS_HEAD.match(head) if kind == "alias" else None
            here = unit.at(unit.line_of(offset))
            if here not in hosted and (kind == "type" and DEFINED_TYPE.match(head) and head.endswith("}") or
                                       alias and TYPE_TOKEN.findall(alias[2])[-1:] != [name]):
                hosted.add(here)
                out.append(Finding(
                    "redeclared", *here, f"`{name}` is already declared as a host type, so it cannot also be declared as a "
                    f"type alias here" if alias else f"redefinition of struct/class '{name}' - a host type has this name",
                    hint="rename it, or move it into its own namespace"))
        if name is None and path:
            name, kind = uninitialized_variable(head), "var"
            key = name
        if name is None or name in KEYWORDS or (kind == "func" and "{" not in head):
            continue
        returns, params = function_head(head, name) if kind == "proto" else (None, "")
        if any(CONSTRUCTOR_ARG.match(arg) or arg.strip() in variables for arg in split_params(params)):
            kind, key = "var", name  # `S s(1);` constructs a variable
        detail = None  # what a repeated declaration has to say again: None for a definition, "" for a forward type
        if kind in ("var", "const"):
            variables.add(name)
            if path and first_word(head) in DECL_START | {"extern"}:
                continue
        elif kind == "proto":
            detail = returned(returns, path), "=" in params
        elif kind == "alias":
            alias = ALIAS_HEAD.match(head)
            if not alias:
                continue
            aliases.add((*path, name))
            kind, detail = "type", ("alias", expand("".join(alias[2].split())))
        elif kind == "delegate":
            kind, detail = "type", ("delegate",)  # may repeat, even with another signature
        elif kind == "type" and "{" not in head:
            detail = ""  # `struct Node;`, `enum Mode : uint8;`, and a variable `struct Node n;`
        if kind == "type" and not (detail and detail[0] == "alias"):
            declared.add((*path, name))
        # Separate expansions can have the same mapped location but distinct flattened lines.
        index = unit.line_of(offset)
        file, at = unit.at(index)
        here, slot = (file, at, offset, detail), (kind, key, path)
        if kind == "func":
            defined.setdefault((key, path), head)
        if kind in ("func", "proto") and (key, path) not in differing and (
                first := seen.get(("proto" if kind == "func" else "func", key, path))):
            # A definition's return type is worked out only here, beside a prototype.
            one, other = ((returned(function_head(head, name)[0], path), False), first[3]) if kind == "func" else (
                detail, (returned(function_head(defined[key, path], name)[0], path), False))
            if what := redeclared_what(name, "proto", (one[0], False), (*first[:3], other)):
                differing.add((key, path))
                seen.setdefault(slot, here)
                out.append(Finding("redeclared", file, at, what))
                continue
        first = seen.setdefault(slot, here)
        if first is here:
            # One name is not both a variable and a function.
            other = seen.get(("var" if kind == "proto" else "prototype of", name, path))
            if kind == "proto":
                seen.setdefault(("prototype of", name, path), here)
            if kind in ("var", "proto") and other and other[:2] != (file, at):
                out.append(Finding("redeclared", file, at, redeclared_what(name, "var", None, other)))
            continue
        if first[:2] == (file, at):
            if path and kind != "func" and unit.line_of(first[2]) != index:
                continue  # the namespace pass above owns a repeated include of a variable or type
            if kind == "func":
                if not head.endswith("}"):
                    continue
            elif kind in ("type", "proto") or FUNC_DEF.match(head) or first_word(head) in DECL_START | {"extern"}:
                continue  # Only a variable definition remains, never a namespace or other declaration head.
        if what := redeclared_what(name, kind, detail, first):
            differing.add((key, path))
            out.append(Finding("redeclared", file, at, what))
        elif kind == "type" and first[3] == "":
            seen[slot] = here  # what follows is compared with the definition, not with its announcement
    return out


NAMESPACE_BODY = re.compile(r"namespace\s+([A-Za-z_][\w:]*)\s*\{")
NAMESPACE_HEAD = re.compile(r"(?:inline\s+)?namespace\b")
DEFINED_TYPE = re.compile(r"(?:struct|class|enum(?:\s+class|\s+struct)?)\s+([A-Za-z_]\w*)[^;{}()=]*\{")


def namespace_statements(text, base=0, path=()):
    """(offset, head, namespace path) of every file-scope and named-namespace statement. Anonymous and inline
    namespaces are not entered."""
    for offset, statement in split_statements(text):
        head = statement.lstrip()
        start = base + offset + len(statement) - len(head)
        body = NAMESPACE_BODY.match(head)
        if body and head.endswith("}"):
            yield from namespace_statements(head[body.end():-1], start + body.end(), path + tuple(body[1].split("::")))
        elif head and not head.startswith("#"):
            yield start, head, path


# `function<void()> cb`: DECL reads no parenthesis inside template arguments.
CALLABLE_VARIABLE = re.compile(r"[A-Za-z_][\w:]*<[^;{}=]*>\s*([A-Za-z_]\w*)")


def uninitialized_variable(head):
    """The name a statement like `int32 counter` or `std::vector<int32> items` declares without an initializer."""
    m = DECL.match(head + ";")
    if m and m.end() == len(head) or (m := CALLABLE_VARIABLE.fullmatch(head)):
        if first_word(head) not in NOT_A_VARIABLE and m.group(1) not in KEYWORDS:
            return m.group(1)
    return None


def param_types(params):
    """A parameter list as a comparable tuple of types: the parameter names, the whitespace and any default dropped."""
    types = []
    for part in split_params(params):
        part = part.split("=")[0].strip()
        if not part:
            continue
        words = part.replace("*", " * ").replace("&", " & ").split()
        if len(words) > 1 and IDENT.fullmatch(words[-1]) and words[-1] not in KEYWORDS:
            words = words[:-1]
        types.append("".join(words))
    return tuple(types)


TYPE_DEFINITION = re.compile(r"\b(?:struct|class)\s+([A-Za-z_]\w*)\s*(?::(?!:)[^;{}]*)?\{")


def type_definition_counts(text):
    """Counter of TYPE_DEFINITION names, shared by the rules that ask; do not mutate."""
    return text_index(text, _type_definition_counts)


def _type_definition_counts(text):
    return Counter(TYPE_DEFINITION.findall(text))
TYPE_TAIL = re.compile(r"\s*(?:#line\b[^\n]*\s*)*")
AFTER_TYPE = re.compile(r"(?:(?:const|volatile)\s+)*" + _DECL_PAIR + r"(?=[(;,\[\{]|=(?!=))")
DECL_START = frozenset('struct class enum namespace template using typedef void return if for while'.split())
NOT_A_VARIABLE = DECL_START | NOT_A_STATEMENT_HEAD | {"extern", "const", "constexpr", "friend", "import", "export"}
WORD_OPERATORS = frozenset('and or not bitand bitor xor compl and_eq or_eq xor_eq not_eq'.split())
PREFIX_WORDS = WORD_OPERATORS | {'sizeof', 'alignof', 'new', 'delete'}
LITERAL_START = re.compile(r'''\s*L?R?["']''')
MEMBER_CHAIN = re.compile(r'(?:\.|->)\s*[A-Za-z_]')
# `S t(1)`, `int32 k[2]`, `std::vector<S> v(3)`: a declarator, which a `.a()` line cannot continue.
DECLARATOR_HEAD = re.compile(r'(?:(?:const|constexpr|static|inline|mutable)\s+)*[A-Za-z_][\w:]*(?:\s*<[^;{}()]*>)?(?:::\w+)*'
                             r'(?:\s+const\b)?(?:\s*[*&]+\s*|\s+)[A-Za-z_]\w*\s*(?:[(\[{]|\Z)')
STATEMENT_PREFIX = re.compile(r'(?:else\b|do\b|default\s*:(?!:)|case\b[^:?]*:(?!:)|[A-Za-z_]\w*\s*:(?!:))\s*')
CONTROL_HEAD = re.compile(r'(?:if(?:\s+constexpr)?|while|for|switch)\s*\(')
RESULT_WORDS = frozenset(('return', 'throw', 'co_return', 'co_yield', 'co_await'))
LINE_ROW = re.compile(r'^#[^\n]*\n?', re.M)


def chain_operand(unit, at, designator=False):
    """Whether the statement still open before the `.name` or `->name` at `at` can take it: an expression ending in a
    name, a call, a subscript, a braced value or a string. A declarator without an initializer (`S t`, `S t(1)`,
    `int32 a = 1, b`) cannot, and neither can a number or a keyword. With designator=True `.name =` follows, which
    after an initialized entry (`{ .x = 1`) is a missing comma instead."""
    text, last = unit.text, back_token(unit, at)
    if last < 0:
        return False
    if text[last] == '}':
        # `= S{1}` or `S{1}`, not the end of a block or a type.
        opener = text_index(text, bracket_openers).get(last)
        if opener is None or not is_word(text, i := back_token(unit, opener)) and text[i:i + 1] != '>':
            return False
        start, stop, braced = statement_openers(text, opener)[0], opener, '{}'
    else:
        start, stop, braced = statement_openers(text, last + 1)[0], last + 1, ''
    tail = LINE_ROW.sub('', text[start:stop]).strip() + braced
    while True:
        if head := CONTROL_HEAD.match(tail):
            tail = tail[matching_bracket(tail, head.end() - 1, '(', ')') + 1:].lstrip()
        elif prefix := STATEMENT_PREFIX.match(tail):
            tail = tail[prefix.end():]
        else:
            break
    word = re.search(r"[\w.']+\Z", tail)
    if not tail or not (word or tail[-1] in ')]}"') or first_word(tail) in DECL_START - {'return'}:
        return False
    if word and not unit.in_literal(last) and (word[0][0].isdigit() or word[0] in KEYWORDS - {'this'}):
        return False
    parts = split_params(tail)
    assigned = top_level_assign(' ' + parts[-1], 1, len(parts[-1]) + 1)
    if designator and assigned:
        return False
    if MEMBER_CHAIN.match(tail) or first_word(tail) in RESULT_WORDS or assigned:
        return True
    if DECLARATOR_HEAD.match(tail) or STMT_DECL.match(tail):
        return False
    return len(parts) == 1 or re.search(r'\.|->|\)\s*\Z', parts[0]) is not None  # `b.go(), b`, `{ b.x, b`


DESIGNATOR = re.compile(r'\.\s*[A-Za-z_]\w*\s*=(?!=)')


def in_open_list(text, at):
    """Whether `at` lies inside a `(` or `[` its statement opened earlier: a leading `.name(` there continues an argument,
    since no `;` can end a statement inside the list. A brace on the way back (a lambda body) gives up."""
    depth = 0
    for i in range(at - 1, -1, -1):
        ch = text[i]
        if ch in ')]':
            depth += 1
        elif ch in '([':
            if not depth:
                return True
            depth -= 1
        elif ch in ';{}' and not depth:
            return False
    return False


def type_semicolons(unit):
    out, text = [], unit.text
    types = semantic_types(unit) | {'auto'} | set(TYPE_DEFINITION.findall(text))
    for kind in TYPE_DEFINITION.finditer(text):
        close = matching_bracket(text, kind.end() - 1, '{', '}')
        if close == len(text):
            continue
        # unit.text blanks attributes, but an attribute cannot continue a type definition.
        after = TYPE_TAIL.match(unit.source_text, close + 1).end()
        if after < len(text) and not unit.source_text.startswith(('}', '[['), after):
            word = IDENT.match(text, after)
            if not word:
                continue
            if word[0] not in DECL_START:
                decl = AFTER_TYPE.match(text, after)
                if not decl or (decl['type'] not in types and not decl['type'].startswith('std::')):
                    continue
        file, line = unit.at(unit.line_of(close))
        out.append(Finding('stmt', file, line, f"expected ; after definition of `{kind[1]}`"))
    return out


def brace_statement(here):
    """Only trust a balanced initializer after the opening brace, never a possible cast or prefix."""
    _, brace, tail = here.rpartition('{')
    line = tail.lstrip()
    decl = STMT_DECL.match(line)
    return (brace and decl and line[decl.end()] == '=' and ';' not in line and not line_delta(line)
            and first_word(line) not in NOT_A_STATEMENT_HEAD
            and (last := re.search(r'\b\w+$', line)) and last[0] not in PREFIX_WORDS)


def unsupported_prefixes(unit, state):
    """Offset -> (prefix, quote) for each literal written with a u, U or u8 prefix. After `#define u "pre"` the
    compiler reads u"a" as the macro and a string, so a macro name is never a prefix."""
    text, out, macros = unit.source_text, {}, state.get("macros", frozenset())
    for start in unit.literal_starts:
        quote = start
        while text[quote] not in "\"'":
            quote += 1
        word = quote
        while word and (text[word - 1].isalnum() or text[word - 1] == "_"):
            word -= 1
        if (text[word:quote] in UNSUPPORTED_PREFIXES - macros
                and not unit.lines[unit.line_of(word)].startswith("#")):
            out[word] = text[word:quote], text[quote]
    return out


def literal_after(unit, a, b):
    """'char' or 'string' when line b opens a literal after line a ends in a number, a name or a call. A literal
    before it is concatenation and a parenthesized type before it a cast."""
    (file, first), (other, last) = unit.at(a), unit.at(b)
    if file != other or last - first != b - a:
        return None  # not consecutive lines of one expansion
    line, here = unit.src[b], unit.lines[a].rstrip()
    start = unit.starts[b] + len(line) - len(line.lstrip())
    index = bisect.bisect_left(unit.literal_starts, start)
    end = unit.starts[a] + len(here) - 1
    if (not LITERAL_START.match(line) or index == len(unit.literal_starts) or unit.literal_starts[index] != start
            or unit.in_literal(end) or not (here[-1].isalnum() or here[-1] in "_)")):
        return None
    if here.endswith(")"):
        depth, i = 0, len(here) - 1
        while i >= 0:
            depth += (here[i] == ")") - (here[i] == "(")
            if not depth:
                break
            i -= 1
        before = here[:max(i, 0)].rstrip()
        if i < 0 or not before or not (before[-1].isalnum() or before[-1] == "_"):
            return None
    elif (last := re.search(r"\w+$", here)[0]) in PREFIX_WORDS or last in KEYWORDS - {"true", "false", "nullptr", "this"}:
        return None
    return "char" if line.lstrip().lstrip("LR")[:1] == "'" else "string"


def rule_stmt(unit, state):
    """Check type definitions, adjacent statements inside a body and literal prefixes Enma does not have."""
    out = type_semicolons(unit)
    for rel in unit.files:
        idx = [i for i in unit.file_lines[rel] if unit.lines[i].strip() and not unit.lines[i].startswith("#")]
        for a, b in zip(idx, idx[1:]):
            here, nxt = unit.lines[a].strip(), unit.lines[b].strip()
            if here.endswith(CONTINUES):
                continue
            if (nxt.startswith("...") or (nxt.startswith(CONTINUES[:-1]) and not nxt.startswith("."))
                    or (MEMBER_CHAIN.match(nxt) and (in_open_list(unit.text, unit.starts[b]) or chain_operand(
                        unit, unit.starts[b], DESIGNATOR.match(nxt) is not None)))):
                continue
            got = None
            if unit.depth[a] == unit.depth[b]:
                if unit.depth[a] < 1 or line_delta(unit.lines[a]) != 0 or first_word(here) in NOT_A_STATEMENT_HEAD:
                    continue
                if first_word(nxt) in NOT_A_STATEMENT_HEAD:
                    decl = STMT_DECL.match(here)
                    if not decl or here[decl.end()] != '=':
                        continue
                # A boolean literal can complete a scalar conversion, but not a parenthesized value.
                if first_word(nxt) in ('true', 'false'):
                    conversion = re.search(r'=\s*\(\s*(\w+)\s*\)$', here)
                    if conversion and conversion[1] in NUMERIC:
                        continue
                got = literal_after(unit, a, b)
            elif (unit.depth[b] < 1 or unit.depth[a] + line_delta(here) != unit.depth[b]
                  or nxt.startswith('.') or first_word(nxt) in WORD_OPERATORS or not brace_statement(here)
                  or LITERAL_START.match(unit.src[b])):
                continue
            if nxt.startswith("."):
                got = "."
            elif IDENT.match(nxt):
                got = "identifier"
            elif not got:
                continue
            # A designator after a missing comma, as in `{ .x=1 .y=2 }`.
            if DESIGNATOR.match(nxt):
                what, hint = "expected , got .", "add a comma between the entries"
            else:
                what, hint = f"expected ; got {got}", "add `;` at the end of the statement before this line"
            out.append(Finding("stmt", rel, unit.at(b)[1], what, hint=hint))
    reported = {(f.file, f.line) for f in out}
    for offset, (prefix, quote) in unsupported_prefixes(unit, state).items():
        file, line = unit.at(unit.line_of(offset))
        if (file, line) not in reported:
            reported.add((file, line))
            kind = "string" if quote == '"' else "char"
            out.append(Finding("stmt", file, line, f"`{prefix}` {kind} prefix is not supported; Enma accepts only L and R"))
    return out


SWITCH_HEAD = re.compile(r'\bswitch\s*\(')
SWITCH_BINDING = re.compile(r'\b(?:const|constexpr|using|struct|class|enum|typedef)\b')
SWITCH_LABEL = re.compile(r"[{}]|\bswitch\b|\b(?:default|case\b\s*((?:[+-]\s*)?[0-9][\w']*|[A-Za-z_]\w*(?:::\w+)*))\s*:(?!:)")


def switch_rebound(text, start, stop, name):
    for token in SWITCH_BINDING.finditer(text, start, stop):
        decl = PARAM_DECL.match(text, token.start(), stop)
        if decl and (decl['name'] == name or name in further_names(text, decl.end())):
            return True
    return False


def discarded_possible(statement):
    return (re.search(r'\bauto\b', statement.partition('{')[0])
            or re.search(r'\btemplate\b|\bif\s+constexpr\b|[(,]\s*(?:const\s+)?auto\b', statement))


def rule_switch(unit, state):
    """Compare simple label spellings, not the values of arbitrary expressions."""
    text, out = unit.text, []
    starts = {skip_space(text, paren_end(text, head.end()) + 1, len(text))
              for offset, statement in unit.statements() if 'switch' in statement and not discarded_possible(statement)
              for head in SWITCH_HEAD.finditer(text, offset, offset + len(statement))}
    if not starts:
        return out
    depth, active = 0, None
    for token in SWITCH_LABEL.finditer(text, min(starts)):
        if token[0] == 'switch':
            active = None  # Discard the enclosing switch even if the nested body has no braces.
        elif token[0] == '{':
            depth += 1
            if token.start() in starts:
                active, start, seen, pending = depth, token.end(), set(), []
        elif token[0] == '}':
            if active == depth:
                out.extend(pending)
                active = None
            depth -= 1
        elif active is not None:
            # Character literals of equal length are identical in the masked text.
            label = 'default' if not token[1] else 'case ' + unit.source_text[token.start(1):token.end(1)]
            if label in seen:
                if token[1] and IDENT.match(token[1]) and switch_rebound(
                        text, start, token.start(), token[1].split('::')[0]):
                    continue  # Equal spellings can refer to different local constants.
                file, line = unit.at(unit.line_of(token.start()))
                pending.append(Finding('switch', file, line, f'duplicate `{label}` label'))
            seen.add(label)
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
        return name, args[:paren_end(args, 0)]
    return None, None


def outer_delimiters(text, start, stop):
    """Absolute offsets in the masked source. A nested expression cannot close an outer template."""
    stack = []
    middle = 0
    for token in SYNTAX_TOKEN.finditer(text, start, stop):
        op = token[0]
        if op in OPEN:
            stack.append(CLOSE[OPEN.index(op)])
        elif stack:
            if op == stack[-1]:
                stack.pop()
        elif op == '?':
            # Only the middle operand admits an unparenthesized comma expression.
            middle += 1
        elif middle:
            if op == ':':
                middle -= 1
        elif op in ('<', '>', ',', '='):
            yield token.start(), op


def _list_commas(text, start, stop, angles, *, call=False):
    """Comma offsets and whether a tentative `<` crossed a default or the end of the list."""
    commas, pending = [], []
    ambiguous = False
    for pos, op in outer_delimiters(text, start, stop):
        if op == ',':
            commas.append(pos)
        elif angles and op == '<':
            pending.append(len(commas))
        elif pending and op == '>':
            # Commit only this pair. In `a = x < 2, pair<T,U> b = ...` the inner comma stays hidden.
            del commas[pending.pop():]
        elif pending and op == '=' and not call:
            pending.clear()
            ambiguous = True
    if call and pending:
        # Keep the conservative lower bound for ambiguous calls such as `f(a < b, c)`.
        del commas[pending[0]:]
    return commas, ambiguous or bool(pending)


def param_spans(text, start, stop, angles=True, *, call=False):
    """Comma-separated slices, including the final part even with an unmatched comparison."""
    if text.find(',', start, stop) >= 0:
        commas, _ = _list_commas(text, start, stop, angles, call=call)
        for i in commas:
            yield start, i
            start = i + 1
    yield start, stop


def split_params(params, angles=True, *, call=False):
    """Declarations nest paired <>; calls can also read them as comparisons."""
    parts = (params[a:b] for a, b in param_spans(params, 0, len(params), angles, call=call))
    return [p for p in parts if p.strip()]


def ambiguous_defaults(defaults):
    """Unclosed `<` or a second default inside apparent angles, as in `a=x<2, bool b=x>2`."""
    return _list_commas(defaults, 0, len(defaults), True)[1]


def arity_of(params):
    """(fewest, most) accepted arguments, with None for an unbounded maximum."""
    parts = split_params(params)
    minimum, variadic, optional = 0, False, False
    for part in parts:
        optional = optional or "=" in part
        # `Ts... xs` and `...` can be empty; `std::tuple<Ts...> row` is still one parameter.
        if "..." in part and re.search(r"\.\.\.(?:\s*[A-Za-z_]\w*)?\s*\Z", part):
            variadic = True
        elif not optional:
            minimum += 1
    return minimum, None if variadic else len(parts)


def count_args(text, angles):
    """How many top-level arguments a call's parenthesis holds. Counted BOTH with and without `<>` as nesting, because
    neither reading is safe alone: `f(a < b, c)` is two arguments and `f(std::map<int, int>())` is one, and a rule that
    picks one reading invents a false positive on the other. A finding needs both readings to disagree with the
    declaration."""
    return sum(1 for _ in param_spans(text, 0, len(text), angles, call=True)) if text.strip() else 0


def call_arity(args):
    """Bound the possible counts without guessing the size of a dependent expansion."""
    if "..." in args:
        # Count fixed arguments separately per reading: a comma in <Ts..., T> may hide the pack.
        parts = split_params(args, angles=False, call=True)
        fixed = sum(not part.rstrip().endswith("...") for part in parts)
        if fixed < len(parts):
            nested = sum(not part.rstrip().endswith("...") for part in split_params(args, call=True))
            return min(fixed, nested), None
    plain = count_args(args, False)
    angled = count_args(args, True) if '<' in args else plain
    return min(plain, angled), max(plain, angled)


def arity_text(lo, hi):
    if hi is None:
        return f"at least {lo}"
    return str(lo) if lo == hi else f"{lo} to {hi}"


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
    braces = text_index(text, brace_pairs)
    for m in CALL_HEAD.finditer(text):
        name = m.group(1)
        if name in KEYWORDS:
            continue
        close = paren_end(text, m.end())
        tail = BODY_TAIL.match(text, close + 1)
        at = tail.end()
        if text[at:at + 1] != "{":
            continue
        i = braces.get(at)
        if i is None:
            continue
        line = unit.line_of(m.start())
        before = unit.lines[line][:m.start() - unit.starts[line]].split()
        while before and before[-1] in FUNCTION_MODIFIERS:
            before.pop()
        ret = before[-1].strip("*&") if before else ""
        out.append((ret, name, m.start(), at, i))
    return out


def brace_pairs(text):
    """`{` offset -> the `}` that closes it, counting braces only."""
    pairs, stack = {}, []
    for m in BRACE.finditer(text):
        if m[0] == "{":
            stack.append(m.start())
        elif stack:
            pairs[stack.pop()] = m.start()
    return pairs


# Indexes that depend on nothing but bracket offsets; same_brackets() texts share them.
BRACKET_INDEXES = frozenset((BracketPairs, brace_pairs))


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


def local_lambda_shadows(text, start, end):
    """Name -> visible intervals for direct lambda initializers in one named body."""
    initializers = {}
    for fn in lambda_definitions(text, start + 1, end):
        after = skip_space(text, fn.stop + 1, end)
        if after < end and text[after] in ';,':  # `auto n = [](){...}();` binds the result, not the lambda.
            initializers[fn.start] = after
    if not initializers:
        return {}

    def binding(name, at):
        equal = skip_space(text, at + len(name), end)
        if equal < end and text[equal] == '=':
            return initializers.get(skip_space(text, equal + 1, end))

    shadows, blocks = {}, []
    for name, at, _, close in loop_scope_declarations(text, start + 1, end, ()):
        if begin := binding(name, at):
            shadows.setdefault(name, []).append((begin, close))
    for token in SEPARATOR_BRACE_OR_SEMICOLON.finditer(text, start, end + 1):
        if token[0] == '{':
            blocks.append([])
        elif token[0] == '}':
            for name, begin in blocks.pop():
                shadows.setdefault(name, []).append((begin, token.start()))
            if not blocks:
                break
        decl = PARAM_DECL.match(text, token.end(), end)
        if not decl or not declaration_type(decl, ()):
            continue
        first = decl['name'], decl.start('name')
        for name, at in (first, *further_declarations(text, decl.end())):
            if begin := binding(name, at):
                blocks[-1].append((name, begin))
    return shadows


def arity_message(name, counts, got):
    if len(counts) == 1:
        wants = arity_text(*next(iter(counts)))
        return f"{name}() expects {wants} argument(s), got {got}"
    return f"{name}() has no overload matching {got} argument(s)"


def rule_arity(unit, state):
    """A call whose argument count matches no declaration of that name: Enma's "f() expects N argument(s), got M".
    Only a FREE function declared in the closure is checked. A name a type body also declares as a method is skipped
    whole - a method call resolves against its object, which this tool cannot do - and so is a host name."""
    state = tables(unit, state)
    arity, text = state["arity"], unit.text
    host = state.get("api") or frozenset()
    definitions = {head for _, _, head, _, _ in state['bodies']}
    # A sole `void` denotes no parameters. Do not change the shared signature tables.
    void_names = {name for name, sigs in state['sigs'].items() if sigs == [('void',)]}
    if void_names:
        # Apart from the declaration, allow only standalone calls. Other uses may bind a different callable.
        uses = Counter(IDENT.findall(text))
        uses.subtract(re.findall(r'(?<=[;{}])\s*([A-Za-z_]\w*)\s*\(', text))
        void_names = {name for name in void_names if uses[name] == 1}
        arity = arity | {name: {(0, 0)} for name in void_names}
    body_shadows, local_shadows = [], {}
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
        if m.start() in definitions or (name in void_names and args.strip() == 'void'):
            continue
        fewest, most = call_arity(args)
        if any((hi is None or fewest <= hi) and (most is None or most >= lo) for lo, hi in counts):
            continue
        if lambda_shadows(text, state, name, m.start()):
            continue
        scopes = [scope for scope in body_shadows if scope[0] < m.start() < scope[1]]
        if scopes:
            start, end, params = min(scopes, key=lambda scope: scope[1] - scope[0])
            if name in params:
                continue
            # Only inspect a body once it has a mismatch, never once per call.
            if start not in local_shadows:
                local_shadows[start] = local_lambda_shadows(text, start, end)
            if any(a < m.start() < b for a, b in local_shadows[start].get(name, ())):
                continue
        line = unit.line_of(m.start())
        file, where = unit.at(line)
        got = arity_text(fewest, most)
        if (file, where, name, got) in seen:
            continue
        seen.add((file, where, name, got))
        message = arity_message(name, counts, got)
        decls = state["file_scope"].get(name)
        if len(counts) == 1 and decls:
            message += " (declared at %s:%s)" % decls[0][:2]
        out.append(Finding("arity", file, where, message))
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


AFTER_BODY = re.compile(r"\s*([A-Za-z_#}]\w*|\Z)")


def further_declarations(text, start):
    """Additional declarator names with their offsets. Unlike further_names(), this is for lexical-scope events. A
    balanced group is jumped over whole: called at a function head, a nested walk would cross the entire body."""
    pairs = text_index(text, BracketPairs)
    opens, closes, find = pairs.opens, pairs.closes, bisect.bisect_left  # BracketPairs.get, inlined: a hot loop
    at = start
    while token := DECL_DELIMITER.search(text, at):
        ch = token[0]
        if ch in OPEN:
            k = find(opens, token.start())
            if k == len(opens) or opens[k] != token.start() or closes[k] < 0:
                return
            at = closes[k] + 1
            if ch == '{' and (word := AFTER_BODY.match(text, at)) and word[1] not in WORD_OPERATORS:
                return  # a function body, not `= S{1}`: walking on would cross every later function
            continue
        at = token.end()
        if ch in ';)}':
            return
        if ch == ',' and (decl := NEXT_DECL.match(text, at)):
            yield decl.group(1), decl.start(1)


def semantic_types(unit):
    """Types safe enough to distinguish `T* name` declarations from multiplication at a statement boundary."""
    return set(text_index(unit.text, _semantic_types))


def _semantic_types(text):
    out = set(NUMERIC) | {'void', 'char', 'wchar', 'string', 'wstring'}
    for line in text.split("\n"):
        head = line.lstrip()
        for pattern in (TYPE_DECL, USING_DECL, DELEGATE_DECL):
            if m := pattern.match(head):
                out.add(m.group(1))
    return out


def parameters_between(text, start, stop):
    """(name, offset) for one top-level parameter list, whose bounds exclude its parentheses."""
    return [(m['name'], m.start('name')) for a, b in param_spans(text, start, stop)
            if (m := PARAM_DECL.match(text, a, b))]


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
        body_end = parse_flow_statement(text, cond_close + 1, end, flow=False)[0]
        if body_end <= cond_close:
            continue
        out.append((decl['name'], decl.start('name'), match.start(), body_end))
    return out


@dataclass(frozen=True)
class LambdaDefinition:
    start: int
    body: int
    stop: int
    types: tuple
    captures: tuple
    params: tuple
    tail: int  # the end of the parameter list, before any `mutable` or `-> type`
    generic: bool

    def declarations(self):
        """(name, declaration, scope-open, scope-close), matching loop_scope_declarations."""
        for name, at in self.types:
            yield name, at, self.start, self.stop + 1
        for capture in self.captures:
            if capture['init']:
                yield capture['name'], capture.start('name'), self.body, self.stop + 1
        for param in self.params:
            yield param['name'], param.start('name'), self.start, self.stop + 1


def lambda_definitions(text, start, end):
    """The lambdas lying wholly in [start, end), from one walk of the whole text: a bounded walk finds exactly those,
    and the rules ask once per function body."""
    starts, found = text_index(text, _lambda_index)
    return [fn for fn in found[bisect.bisect_left(starts, start):bisect.bisect_left(starts, end)] if fn.stop < end]


def _lambda_index(text):
    found = list(_lambda_definitions(text, 0, len(text)))
    return [fn.start for fn in found], found


def _lambda_definitions(text, start, end):
    """An init-capture can itself contain subscripts or lambdas. Only the capture and body are mandatory."""
    for head in LAMBDA_HEAD.finditer(text, start, end):
        prev = head.start() - 1
        while prev >= 0 and text[prev].isspace():
            prev -= 1
        # `table [i](...)` is a subscript, but `return [i](...)` starts a lambda.
        if prev >= 0 and (text[prev].isalnum() or text[prev] in '_)]'):
            keyword = prev + 1 - len('return')
            if keyword < 0 or not word_here(text, keyword, 'return'):
                continue
        cap_end = matching_bracket(text, head.start(), '[', ']', end)
        if cap_end >= end:
            continue
        types = LAMBDA_TYPES.match(text, cap_end + 1, end)
        at = skip_space(text, types.end() if types else cap_end + 1, end)
        params, auto = (), None
        if at < end and text[at] == '(':
            close = matching_bracket(text, at, '(', ')', end)
            if close >= end:
                continue
            auto = AUTO_WORD.search(text, at, close)
            params = tuple(m for a, b in param_spans(text, at + 1, close) if (m := PARAM_DECL.match(text, a, b)))
            at = close + 1
        body = LAMBDA_BODY_TAIL.match(text, at, end).end()
        if body >= end or text[body] != '{':
            continue
        stop = matching_bracket(text, body, '{', '}', end)
        if stop < end:
            captures = tuple(m for a, b in param_spans(text, head.end(), cap_end, angles=False)
                             if (m := LAMBDA_CAPTURE.match(text, a, b)) and m['name'] not in KEYWORDS)
            names = tuple(parameters_between(text, *types.span('types'))) if types else ()
            yield LambdaDefinition(head.start(), body, stop, names, captures, params, at, bool(types or auto))


AUTO_WORD = re.compile(r'\bauto\b')


def lambda_shadows(text, state, name, at, receiver=False):
    """Look up only inside the body: the initializer in `[f=f()]` still calls the outer f."""
    if 'lambda_bindings' not in state:
        bindings = {}
        for fn in lambda_definitions(text, 0, len(text)):
            for capture in fn.captures:
                bindings.setdefault(capture['name'], []).append((fn.body, fn.stop, bool(capture['init'])))
            for param in fn.params:
                bindings.setdefault(param['name'], []).append((fn.body, fn.stop, param['type'] == 'auto'))
        state['lambda_bindings'] = bindings
    return any(a < at < b and (not receiver or unknown)
               for a, b, unknown in state['lambda_bindings'].get(name, ()))


def lambda_scope_declarations(text, start, end):
    return [decl for fn in lambda_definitions(text, start, end) for decl in fn.declarations()]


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
    # A local used above its declaration in the same block is `undefined symbol` unless something outer -
    # a global, a namespace member, an import - could be the name meant; only a fully local scope is judged.
    bodies = state['bodies']
    body_starts = [body[3] for body in bodies]

    def in_body(at):
        k = bisect.bisect_right(body_starts, at) - 1
        return k >= 0 and at < bodies[k][4]
    outer = {name for at, name in locals_ if not in_body(at)} | set(state.get('macros', ()))
    # Any enumerator is an outer name: `Mode m = idle; int32 idle = 3;` reads the enumerator.
    for m in ANY_ENUM_BODY.finditer(text):
        outer.update(part.split('=')[0].strip() for part in m[1].split(','))
    judge_order = not re.search(r'\busing\s+namespace\b|^[ \t]*import\b', text, re.M)

    for _, fn, head, start, end in state['bodies']:
        params = parameter_declarations(text, head, fn)
        lo, hi = bisect.bisect_right(local_pos, start), bisect.bisect_left(local_pos, end)
        loop_decls = loop_scope_declarations(text, start + 1, end, types)
        lambda_decls = lambda_scope_declarations(text, start + 1, end)
        scoped_decls = loop_decls + lambda_decls
        declarations = params + [(name, at) for at, name in locals_[lo:hi]] + [(n, at) for n, at, _, _ in scoped_decls]
        decl_at = {at: name for name, at in declarations if start < at < end}
        # `if (int32 v = g(1); v > 0) { ... }`: a head declaration is in scope for the whole statement, else included.
        heads = [(d['name'], m.start(), parse_flow_statement(text, m.start(), end, flow=False)[0], d.start('name'))
                 for m in CONDITION_HEAD.finditer(text, start + 1, end)
                 if (d := PARAM_DECL.match(text, m.end())) and d['type'] not in NOT_A_TYPE]

        modelled = {at for _, at in declarations}.union(at for _, _, _, at in heads)
        rebound, sites = {}, {}

        def maybe_rebound(name, at):
            """Whether a position this rule does not model - a structured binding, a parameter of a local prototype -
            may bind the name at or before `at`."""
            if name not in rebound:
                if not sites:
                    sites.update(name_sites(text, head, end))
                rebound[name] = next((site for site in sites[name] if site not in modelled
                                      and name_role(unit, site, len(name)) == 'binding'), end)
            return rebound[name] <= at

        # The function body and its parameters are one scope. Every inner pair of braces is a child block; treating an
        # initializer's braces as an empty child is harmless because its declarator precedes the opener.
        events = []
        # Init-captures bind at the body brace, not while evaluating their right-hand sides.
        delayed = {}
        for name, at, opened, closed in scoped_decls:
            if opened > at:
                delayed[at] = opened
                continue
            events.append((opened, 0, 'open', ''))
            events.append((closed, 3, 'close', ''))
        for at, name in decl_at.items():
            events.append((delayed.get(at, at), 1, 'decl', (name, at)))
        for brace in BRACE.finditer(text, start + 1, end):
            events.append((brace.start(), 0, 'open' if brace[0] == '{' else 'close', ''))
        events.sort()

        # The block each declaration belongs to, by the offset of its opening event: the braces and declarations only.
        later, openers = {}, [start]
        for at, _, kind, payload in events:
            if kind == 'open':
                openers.append(at)
            elif kind == 'close':
                if len(openers) > 1:
                    openers.pop()
            elif kind == 'decl':
                later.setdefault(payload[0], []).append((payload[1], openers[-1]))
        # Two sorted runs: the sort merges them in one pass.
        events.extend((ident.start(), 2, 'use', ident.group(0)) for ident in identifiers(text, start + 1, end))
        events.sort()

        root = {}
        for name, at in params:
            root[name] = at
        scopes, expired, reported, openers = [root], {}, set(), [start]
        for at, _, kind, payload in events:
            if kind == 'open':
                scopes.append({})
                openers.append(at)
                continue
            if kind == 'close':
                if len(openers) > 1:
                    openers.pop()
                if len(scopes) > 1:
                    closed = scopes.pop()
                    close_file, close_line = unit.at(unit.line_of(at))
                    for old, declared in closed.items():
                        expired[old] = (declared, close_file, close_line)
                continue
            if kind == 'decl':
                name, at = payload
                if name in scopes[-1]:
                    file, line = unit.at(unit.line_of(at))
                    first_file, first_line = unit.at(unit.line_of(scopes[-1][name]))
                    out.append(Finding('scope', file, line,
                                       f'`{name}` is already declared in this block at {first_file}:{first_line}'))
                else:
                    scopes[-1][name] = at
                continue
            name = payload
            if name in KEYWORDS or name in globals_ or at in decl_at:
                continue
            if not own_name(text, at, at + len(name)) or any(name in scope for scope in reversed(scopes)):
                continue
            old = expired.get(name)
            if old is None:
                declared = next((d for d, block in later.get(name, ()) if d > at and block == openers[-1]), None)
                if declared is not None and any(n == name and a <= at < b for n, a, b, _ in heads):
                    declared = None
                if declared is not None and judge_order and name not in outer and (file_line := unit.at(
                        unit.line_of(at))) + (name,) not in reported and not lambda_shadows(text, state, name, at) and (
                        name_role(unit, at, len(name)) != 'label' and not maybe_rebound(name, at)):
                    reported.add(file_line + (name,))
                    first_file, first_line = unit.at(unit.line_of(declared))
                    out.append(Finding('scope', *file_line, f"undefined symbol '{name}' - it is declared later in "
                                                            f"this block, at {first_file}:{first_line}"))
                continue
            file, line = unit.at(unit.line_of(at))
            declared, close_file, close_line = old
            first_file, first_line = unit.at(unit.line_of(declared))
            key = (file, line, name)
            if key in reported or name_role(unit, at, len(name)) == 'label' or maybe_rebound(name, at):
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


def close_of(text, at, end):
    """Offset of the bracket closing the one at `at`, or `end` when nothing closes it before that."""
    close = text_index(text, BracketPairs).get(at)
    return end if close is None or close > end else close


def statement_tail(text, at, end):
    """End of one semicolon statement, ignoring delimiters nested inside it."""
    while token := BRACKETS.search(text, at, end):
        if token[0] == ';':
            return token.end()
        at = close_of(text, token.start(), end) + 1 if token[0] in OPEN else token.end()
    return end


def either(a, b):
    """True when one is, else None (undecided) when one is, else False."""
    return True if a or b else None if a is None or b is None else False


def flow_condition(condition):
    """The value the compiler folds a condition to: True for `true` or `1`, False for `false` or `0`, None for another
    lone literal (not compile-checked). Anything else, `!false`, `1 == 1` and a named constant included, is
    `'open'`: both ways count as possible."""
    value = condition.rpartition(';')[2].strip()
    while value.startswith('(') and matching_bracket(value, 0, '(', ')') == len(value) - 1:
        value = value[1:-1].strip()
    if value in ('true', '1'):
        return True
    if value in ('false', '0'):
        return False
    return None if value == 'nullptr' or SYNTAX_NUMBER.fullmatch(value) else 'open'


def parse_flow_statement(text, at, end, depth=0, flow=True):
    """(next offset, completes, breaks) of one statement: whether control can run past its end, and whether a `break`
    reachable in it leaves the loop or switch around it. None is an undecided shape, never reported. With flow=False
    only the offset is wanted."""
    at = skip_space(text, at, end)
    if at >= end:
        return end, True, False
    if text[at] == '{':
        close = close_of(text, at, end)
        completes, breaks = flow_block(text, at + 1, close, depth + 1) if flow else (None, None)
        return min(close + 1, end), completes, breaks
    word = IDENT.match(text, at, end)
    word = word[0] if word else ''
    if word in FLOW_JUMPS:
        return statement_tail(text, at, end), False, word == 'break'
    if (label := STATEMENT_LABEL.match(text, at, end)) and word not in KEYWORDS:
        return parse_flow_statement(text, label.end(), end, depth + 1, flow)  # `done: return 0;`
    if word in ('case', 'default') and (inside := case_label_end(text, at, end)):
        # Outside flow_block's own labels: a braceless switch body, or a label nested in a case's block.
        return parse_flow_statement(text, inside, end, depth + 1, flow)[0], None, None
    if word == 'defer':
        body = skip_space(text, at + len(word), end)
        close = close_of(text, body, end) if text[body:body + 1] == '{' else end
        return (close + 1, True, False) if close < end else (end, None, None)
    if depth >= FLOW_DEPTH_MAX:
        return end, None, None
    if word in ('if', 'switch', 'for', 'while'):
        cond = skip_space(text, at + len(word), end)
        folded = word == 'if' and word_here(text, cond, 'constexpr')
        if folded:
            cond = skip_space(text, cond + len('constexpr'), end)
        if cond >= end or text[cond] != '(':
            return end, None, None
        close = close_of(text, cond, end)
        condition = text[cond + 1:close]
        if word == 'switch':
            body = skip_space(text, close + 1, end)
            if flow and text[body:body + 1] == '{':
                stop = close_of(text, body, end)
                return min(stop + 1, end), flow_block(text, body + 1, stop, depth + 1, switch=True)[0], False
            return parse_flow_statement(text, close + 1, end, depth + 1, False)[0], None, False
        nxt, completes, breaks = parse_flow_statement(text, close + 1, end, depth + 1, flow)
        if word != 'if':
            return nxt, loop_completes(word, condition, breaks) if flow else None, False
        # At the recursion bound `nxt` is only a conservative stop, so it cannot prove there was no matching else.
        other = (None, None) if completes is None and breaks is None else (True, False)
        tail = skip_space(text, nxt, end)
        if word_here(text, tail, 'else'):
            nxt, *other = parse_flow_statement(text, tail + len('else'), end, depth + 1, flow)
        if not flow:
            return nxt, None, None
        value = flow_condition(condition)
        if value is True:
            other = (completes, breaks)
        elif value is False:
            completes, breaks = other
        completes, breaks = either(completes, other[0]), either(breaks, other[1])
        if value is None or folded:
            # A literal nobody compile-checked, or an arm a template instantiation may discard.
            completes, breaks = completes and None, breaks and None
        return nxt, completes, breaks
    if word == 'do':
        nxt, completes, breaks = parse_flow_statement(text, at + len(word), end, depth + 1, flow)
        tail = skip_space(text, nxt, end)
        stop = statement_tail(text, nxt, end)
        if not flow or not word_here(text, tail, 'while') or breaks is not False:
            return stop, None, False
        cond = skip_space(text, tail + len('while'), end)
        never = completes is False or text[cond + 1:close_of(text, cond, end)].strip() == 'true'
        return stop, False if never else None, False
    if word == 'try':
        nxt, completes, breaks = parse_flow_statement(text, at + len(word), end, depth + 1, flow)
        while word_here(text, tail := skip_space(text, nxt, end), 'catch'):
            cond = text.find('(', tail + len('catch'), end)
            if cond < 0:
                return end, None, None
            nxt, *caught = parse_flow_statement(text, close_of(text, cond, end) + 1, end, depth + 1, flow)
            completes, breaks = either(completes, caught[0]), either(breaks, caught[1])
        return nxt, False if completes is False else None, breaks
    return statement_tail(text, at, end), True, False


CONDITION_HEAD = re.compile(r'\b(?:if|switch|while)\s*(?:constexpr\s*)?\(')
STATEMENT_LABEL = re.compile(r'([A-Za-z_]\w*)\s*:(?!:)')
FLOW_JUMPS = frozenset(('return', 'throw', 'break', 'continue', 'goto'))
GOTO = re.compile(r'\bgoto\b')
CASE_TOKEN = re.compile(r'::|[?:;{}(\[]')


def case_label_end(text, at, end):
    """Offset after the `:` of the `case` or `default` label at `at`; a `::`, a `?:` and a parenthesized part of the
    label are passed over. None when there is no such colon."""
    ternary = 0
    while token := CASE_TOKEN.search(text, at, end):
        ch, at = token[0], token.end()
        if ch in '([':
            at = close_of(text, token.start(), end) + 1
        elif ch == '?':
            ternary += 1
        elif ch == ':':
            if not ternary:
                return at
            ternary -= 1
        elif ch in ';{}':
            return None
    return None


def loop_completes(keyword, condition, breaks):
    """Whether a `for`/`while` completes. Only `true` and `1` (while), and an empty or `true` for-condition, are
    infinite: the compiler does not evaluate `constexpr bool K = true` either. An infinite loop completes only
    through a reachable `break` of its own. Any other condition may end the loop, `!false`, `1 == 1` and `i < x`
    included; an unconfirmed literal shape - `(true)`, a `1` for-condition - is left undecided."""
    if keyword == 'for':
        parts = split_top_level(condition, ';')
        if len(parts) != 3:
            return None
        cond = parts[1].strip()
        infinite = cond in ('', 'true')
    else:
        cond = condition.strip()
        infinite = cond in ('true', '1')
    if infinite:
        return breaks
    return None if re.fullmatch(r'\(*\s*(?:true|1)\s*\)*', cond) else True


def split_top_level(text, separator):
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        depth += (ch in '([{') - (ch in ')]}')
        if ch == separator and not depth:
            parts.append(text[start:i])
            start = i + 1
    return parts + [text[start:]]


def flow_block(text, start, end, depth=0, switch=False):
    """(completes, breaks) of the statements in [start, end). Code after a jump is dead until the next label, and a
    `break` there counts for nothing. For a switch body, `completes` is about the whole switch: always without
    `default` (even when every enumerator returns), through a reachable `break`, or off the end of its last label."""
    if depth >= FLOW_DEPTH_MAX:
        return None, None
    at, reachable, breaks, labels, default = start, not switch, False, False, False
    while (at := skip_space(text, at, end)) < end:
        if switch and (word := IDENT.match(text, at, end)) and word[0] in ('case', 'default'):
            inside = case_label_end(text, at, end)
            if inside is None:
                return None, None
            at, reachable, labels, default = inside, True, True, default or word[0] == 'default'
            continue
        if (label := STATEMENT_LABEL.match(text, at, end)) and label[1] not in KEYWORDS:
            at, reachable = label.end(), reachable or None  # some `goto` may land here
            continue
        nxt, completes, broke = parse_flow_statement(text, at, end, depth)
        if nxt <= at:
            return None, None
        if broke and not reachable:
            # Dead code, unless a `goto` enters it. An undecided shape stays undecided: it may hide a case label.
            broke = None if reachable is None or text_index(text, GOTO.search) else False
        breaks = either(breaks, broke)
        reachable = False if reachable is False or completes is False else reachable and completes
        at = nxt
    if not switch:
        return reachable, breaks
    if not labels or not default and breaks is None:
        return None, None
    return True if not default else either(reachable, breaks), False


def lambda_ranges(text, start, end):
    """Bodies whose returns belong to a lambda, not to the containing named function."""
    return [(fn.body, fn.stop) for fn in lambda_definitions(text, start, end)]


def entry_point(text, head, start):
    """Whether the function named at `head`, with its body at `start`, is `main()` outside every namespace and type: the
    one function the compiler lets end without its `return`."""
    return bool(re.fullmatch(r"main\s*\(\s*(?:void\s*)?\)[^{]*", text[head:start])) and (
        text.count("{", 0, head) == text.count("}", 0, head))


def rule_return(unit, state):
    """Return-value consistency plus fallthrough by reachability (flow_block). An undecided shape is never reported,
    and control nesting beyond FLOW_DEPTH_MAX fails open rather than risking Python recursion failure."""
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
        if ret == 'void' or entry_point(text, head, start):
            continue
        if flow_block(text, start + 1, end)[0] is True:
            file, line = unit.at(unit.line_of(head))
            out.append(Finding('return', file, line,
                               f'control reaches the end of `{name}` without a `return`, and it returns a value',
                               hint=f'add a `return` with a value before the closing `}}` of `{name}`'))
    for fn in lambda_definitions(text, 0, len(text)):
        # Asked first, as most lambdas are complete.
        if (flow_block(text, fn.body + 1, fn.stop)[0] is True and returns_value(unit, fn)
                and not in_span(unchecked_spans(unit, state), fn.start)
                and (not fn.generic or lambda_called(unit, state, fn))):
            file, line = unit.at(unit.line_of(fn.start))
            out.append(Finding('return', file, line, 'control reaches the end of this lambda without a `return`, and '
                                                     'it returns a value', hint='return a value on every path'))
    return out


def returns_value(unit, fn):
    """Whether a lambda surely has a return type other than void: the one it names, or that of a returned expression
    without a call, since `return log(x);` may return void."""
    text = unit.text
    declared = const_first(TYPE_TOKEN.findall(text[fn.tail:fn.body].partition('->')[2]))
    if declared:
        name = next((token for token in declared if token != 'const'), '')
        return (declared[-1] in ('*', '&') or name in _calls_NUMERIC or name in type_definition_counts(text)
                or name.startswith('std::') and not name.endswith('_t'))
    if LOCAL_TYPE.search(text, fn.body, fn.stop):
        return False  # a `return` may belong to a method
    nested = lambda_ranges(text, fn.body, fn.stop)
    for m in RETURN_STMT.finditer(text, fn.body, fn.stop):
        if m[1].strip() and not re.search(r'[({]', m[1]) and not any(a < m.start() < b for a, b in nested):
            if not any(start <= m.start() < end for start, end, live in constexpr_arms(text) if live is False):
                return True
    return False


LOCAL_TYPE = re.compile(r'\b(?:struct|class|union)\b')
BOUND_LAMBDA = re.compile(r'\bauto\s+([A-Za-z_]\w*)\s*=\s*\Z')


def lambda_called(unit, state, fn):
    """Whether code the compiler checks surely calls this generic lambda: at once, or as `f(...)` later in the block that
    declares `auto f = [](auto x) {...};`, where `f` is used in no other way."""
    text = unit.text
    if call_at(text, fn.stop + 1) > 0:
        return True
    bound = BOUND_LAMBDA.search(text, max(0, fn.start - 128), fn.start)
    if not bound:
        return False
    if 'lambda_blocks' not in state:
        starts = [other.start for other in lambda_definitions(text, 0, len(text)) if other.generic]
        names = {m[1] for start in starts if (m := BOUND_LAMBDA.search(text, max(0, start - 128), start))}
        blocks, sites, pairs, stack = {}, {}, text_index(text, brace_pairs), []
        for m in word_sites(text, names):
            sites.setdefault(m[0], []).append(m.start())
        starts.reverse()
        for brace in BRACE.finditer(text):
            while starts and starts[-1] < brace.start():
                blocks[starts.pop()] = pairs.get(stack[-1], len(text)) if stack else len(text)
            if brace[0] == '{':
                stack.append(brace.start())
            elif stack:
                stack.pop()
        state['lambda_blocks'] = blocks, sites
    blocks, sites = state['lambda_blocks']
    name, places = bound[1], sites[bound[1]]
    places = places[bisect.bisect_right(places, fn.stop):bisect.bisect_left(places, blocks[fn.start])]
    return bool(places) and all(name_role(unit, at, len(name)) == 'use' and call_at(text, at + len(name)) > 0
                                for at in places) and any(
        not in_span(unchecked_spans(unit, state), at) for at in places)


def rule_call_type(unit, state):
    """Adapter for the typed-call checker, kept separate so its parser can be tested without this driver's CLI."""
    return [Finding('call-type', file, line, message) for file, line, message in check_calls(unit, state)]


SPECIALIZATION_BODY = re.compile(r"^(?:struct|class)\s+([A-Za-z_]\w*)\s*<([^<>{};]*)>\s*(:[^{]*)?\{")
BASE_SPEC = re.compile(r"(virtual\s+)?(public\s+|protected\s+|private\s+)?(virtual\s+)?([A-Za-z_]\w*)(\s*<.*>)?", re.S)


TYPE_ALIAS = re.compile(r"\busing\s+([A-Za-z_]\w*)\s*=\s*([A-Za-z_]\w*(?:\s*<[^;{}]*>)?)\s*;")
TYPEDEF_ALIAS = re.compile(r"\btypedef\s+(?:struct\s+|class\s+)?([A-Za-z_]\w*(?:\s*<[^;{}]*>)?)\s+([A-Za-z_]\w*)\s*;")


def class_table(unit):
    """name -> {'own': {(member, is_method)} declared in the body, 'public': the public names, 'methods': name ->
    [(parameters, offset)], 'fields': name -> type (None unless a plain `T name`), 'bases': [(base key, virtual,
    public)], 'complete': every body statement and base read}. A full specialisation `template<> struct A<int32>` is
    keyed `A<int32>` and replaces the primary as a base. Built once per unit; do not mutate."""
    if unit.classes is None:
        unit.classes = _class_table(unit)
    return unit.classes


def _class_table(unit):
    table, templates, partial, raw = {}, set(), set(), {}
    counts = type_definition_counts(unit.text)
    for offset, statement in unit.statements():
        head = statement.lstrip()
        template = TEMPLATE_HEAD.match(head)
        if template:
            head = head[template.end():].lstrip()
        if (spec := SPECIALIZATION_BODY.match(head)) and template and not template[1].strip():
            key, kind = f"{spec[1]}<{''.join(spec[2].split())}>", spec
        elif (kind := TYPE_BODY.match(head)) and counts[kind[1]] == 1:
            key = kind[1]
            if template:
                templates.add(key)
        else:
            if spec:
                partial.add(spec[1])
            continue
        if key in table:
            table[key]['complete'] = False
            continue
        public = first_word(head) == 'struct'
        entry = table[key] = {'own': set(), 'public': set(), 'methods': {}, 'fields': {}, 'bases': [], 'complete': True}
        base_text = kind[3] if kind is spec else (kind[0].partition(':')[2][:-1] if ':' in kind[0] else '')
        raw[key] = (public, (base_text or '').lstrip(':'))  # before the labels below change `public`
        special = re.compile(rf"(?:(?:explicit|constexpr|inline|virtual)\s+)*~?\s*{kind[1]}\s*\(|[^(){{}}]*\boperator\b")
        body_at = offset + len(statement) - len(head) + kind.end()
        for part_at, part in split_statements(head[kind.end():-1]):
            at, part = body_at + part_at + len(part) - len(part.lstrip()), part.strip()
            while access := ACCESS_LABEL.match(part):
                public = access[0].startswith('public')
                part = part[access.end():].lstrip()
            if not part or special.match(part) or NOT_A_MEMBER.match(part) or (
                    first_word(part) in ('struct', 'class') and part.endswith('}')):
                continue  # a constructor, an operator, a nested type: nothing `x.name` reaches
            name, params = head_params(part)
            names = []
            if name:
                names.append(name)
                entry['methods'].setdefault(name, []).append((params, at))
            elif (field := PARAM_DECL.match(part)) and first_word(part) not in BLOCK_DECL_WORDS | {'using', 'friend'}:
                names.extend((field['name'], *further_names(part, field.end())))
                plain = field['type'] if not field['indirect'] and part[field.end():field.end() + 1] != '[' else None
                entry['fields'].update(dict.fromkeys(names, plain if len(names) == 1 else None))
            elif pointer := POINTER_FIELD.match(part):
                names.append(pointer[1])
                entry['fields'][pointer[1]] = None
                args = part[pointer.end():]
                entry['methods'].setdefault(pointer[1], []).append((args[:paren_end(args, 0)], at))
            else:
                entry['complete'] = False
            entry['own'].update((one, bool(name)) for one in names)
            if public:
                entry['public'].update(names)
    # `using Base = A;` / `typedef A Base;` as a base names the class it stands for, through other aliases too.
    found = [(m[1], m[2]) for m in TYPE_ALIAS.finditer(unit.text)] + [
        (m[2], m[1]) for m in TYPEDEF_ALIAS.finditer(unit.text)]
    uses = Counter(name for name, _ in found)
    aliases = {name: target for name, target in found if uses[name] == 1 and name not in table}
    for key, (public, base_text) in raw.items():
        for part in split_params(base_text) if base_text.strip() else ():
            base = BASE_SPEC.fullmatch(part.strip())
            if not base:
                table[key]['complete'] = False
                continue
            name, args, met = base[4], base[5] or '', set()
            while not args and name in aliases and name not in met:
                met.add(name)
                alias = BASE_SPEC.fullmatch(aliases[name])
                name, args = alias[4], alias[5] or ''
            args = ''.join(args.split())
            if args and f"{name}{args}" in table:
                name = f"{name}{args}"
            elif name not in table or bool(args) != (name in templates) or name in partial:
                table[key]['complete'] = False
                continue
            access = (base[2] or '').strip()
            table[key]['bases'].append((name, bool(base[1] or base[3]), access == 'public' or (public and not access)))
    return table


NOT_A_MEMBER = re.compile(r"using\s+[A-Za-z_]\w*\s*=|(?:typedef|friend)\b")
# `int32 (*cb)(int32)` as a field.
POINTER_FIELD = re.compile(r"[A-Za-z_][\w:]*(?:\s*<[^;{}()]*>)?[\s*&]*\(\s*\*\s*([A-Za-z_]\w*)\s*\)\s*\(")


def inherited_member(table, kind, member):
    """([(base, public)] for each class above `kind` whose own declaration of `member` lookup reaches first, whether
    every class on the way was fully read)."""
    found, complete, met = [], table[kind]['complete'], {kind}
    queue = deque((base, public) for base, _, public in table[kind]['bases'])
    while queue:
        base, public = queue.popleft()
        if base in met:
            continue
        met.add(base)
        entry = table[base]
        complete = complete and entry['complete']
        if member in entry['methods'] or member in entry['fields']:
            found.append((base, public and member in entry['public']))
        else:
            queue.extend((above, public and access) for above, _, access in entry['bases'])
    return found, complete


TYPE_BASES = re.compile(r"\b(?:struct|class)\s+([A-Za-z_]\w*)(?:\s*<[^;{}()]*>)?\s*(?::(?!:)([^;{}]*))?\{")
ANY_ALIAS = re.compile(r"\busing\s+([A-Za-z_]\w*)\s*=([^;{}]*);")
ANY_TYPEDEF = re.compile(r"\btypedef\b([^;{}]*?)\b([A-Za-z_]\w*)\s*;")


def _type_names(text):
    """(type name -> [(base clause, body start, body end)], alias name -> [its target]) over the whole text, whatever
    namespace or template declares them."""
    types, aliases = {}, {}
    for m in TYPE_BASES.finditer(text):
        types.setdefault(m[1], []).append((m[2] or '', m.end(), close_of(text, m.end() - 1, len(text))))
    for m in ANY_ALIAS.finditer(text):
        aliases.setdefault(m[1], []).append(m[2])
    for m in ANY_TYPEDEF.finditer(text):
        aliases.setdefault(m[2], []).append(m[1])
    return types, aliases


OUT_OF_LINE_DEFAULT = re.compile(r"(?:(?<!\w)([A-Za-z_]\w*)|>)\s*::\s*([A-Za-z_]\w*)\s*\(|[;{}=]")


def _defaults_out_of_line(text):
    """{(type, member)} of each `type::member(` with an `=` before the end of its head; the type is None after a `>`."""
    found, pending = set(), []
    for m in OUT_OF_LINE_DEFAULT.finditer(text):
        if m[2]:
            pending.append(m.groups())
        else:
            if m[0] == '=':
                found.update(pending)
            pending.clear()
    return found


def _inherit_answers(text):
    """may_inherit() answers by (kind, member), filled as they are asked for."""
    return {}


def may_inherit(text, kind, member):
    """Whether `member` is written in the body of any type a base clause of `kind` might name, transitively. A
    superset for a hierarchy class_table() could not read: it can cost a finding, never invent one."""
    answers = text_index(text, _inherit_answers)
    if (kind, member) not in answers:
        answers[kind, member] = _may_inherit(text, kind, member)
    return answers[kind, member]


def _may_inherit(text, kind, member):
    types, aliases = text_index(text, _type_names)
    met, queue = {kind}, [name for bases, _, _ in types.get(kind, ()) for name in IDENT.findall(bases)]
    word = re.compile(rf"(?<!\w){member}(?!\w)")
    while queue:
        name = queue.pop()
        if name in met:
            continue
        met.add(name)
        for bases, start, stop in types.get(name, ()):
            if word.search(text, start, stop):
                return True
            queue.extend(IDENT.findall(bases))
        for target in aliases.get(name, ()):
            queue.extend(IDENT.findall(target))
    return False


def own_method_problem(unit, table, kind, member, call, end, unfit_type):
    """Why the arguments starting at `call` do not fit the only method `member` that `kind` itself declares, or None. A
    wrong number of them is left to `arity`."""
    entry = table.get(kind)
    methods = entry['methods'].get(member, ()) if entry and entry['complete'] and member not in entry['fields'] else ()
    if len(methods) != 1 or ambiguous_defaults(methods[0][0]):
        return None
    params, declared = methods[0]
    lo, hi = arity_of(params)
    close = min(paren_end(unit.text, call), end)
    fewest, most = call_arity(unit.text[call:close])
    if fewest != most or fewest < lo or hi is not None and fewest > hi:
        return None
    bad = argument_mismatch(unit, params, call, close, unfit_type)
    if not bad or (kind, member) in text_index(unit.text, _defaults_out_of_line):
        return None
    return f"{kind}.{member}() {bad}" + " (declared at %s:%s)" % unit.at(unit.line_of(declared))


def inherited_problem(unit, table, kind, member, call, end, unfit_type):
    """Why `x.member` (called with its arguments starting at `call`, unless that is negative) is wrong on `kind`, which
    does not mention it itself, or None. A signature is judged only when lookup ends in one fully read base. The
    second item tells whether the member is missing."""
    missing = f"no method `{member}()` on type `{kind}`" if call > 0 else f"no field `{member}` on type `{kind}`"
    if kind not in table:
        return missing, True
    found, complete = inherited_member(table, kind, member)
    if not complete and may_inherit(unit.text, kind, member):
        return None, False
    if len(found) != 1:
        return None if found else missing, True  # two bases: ambiguous_members() owns it
    base, public = found[0]
    if not public:
        return missing, True
    fields, methods = table[base]['fields'], table[base]['methods'].get(member, ())
    if call < 0:
        return None if member in fields else missing, True
    if not methods:
        return missing if fields[member] in NUMERIC else None, False
    # An out-of-line definition may add defaults.
    if any(ambiguous_defaults(params) for params, _ in methods) or (
            None if '<' in base else base, member) in text_index(unit.text, _defaults_out_of_line):
        return None, False
    counts = {(0, 0) if params.strip() == 'void' else arity_of(params) for params, _ in methods}
    close = min(paren_end(unit.text, call), end)
    fewest, most = call_arity(unit.text[call:close])
    where = " (declared at %s:%s)" % unit.at(unit.line_of(methods[0][1])) if len(methods) == 1 else ''
    if not any((hi is None or fewest <= hi) and (most is None or most >= lo) for lo, hi in counts):
        return arity_message(f"{kind}.{member}", counts, arity_text(fewest, most)) + where, False
    if len(methods) == 1 and fewest == most and (
            bad := argument_mismatch(unit, methods[0][0], call, close, unfit_type)):
        return f"{kind}.{member}() {bad}{where}", False
    return None, False


CONVERTED = NUMERIC | {'char'}


def argument_mismatch(unit, params, start, stop, unfit_type):
    """The first argument in [start, stop) its parameter cannot take, None when there is none: a `std::string` for a
    number or the reverse. Only a lone literal and a variable that unfit_type(name, offset, want) knows are judged.
    `bool` takes a string literal, and a `std::string` a literal 0."""
    for number, ((a, b), want) in enumerate(zip(param_spans(unit.text, start, stop, call=True),
                                                signature_types(params)), 1):
        want, value = want.removesuffix('&').removeprefix('const'), unit.source_text[a:b].strip()
        if want not in CONVERTED and want != 'std::string' or _dexpr_zero.fullmatch(value):
            continue
        if _calls_LITERAL_STRING.fullmatch(value):
            got = '' if want == 'bool' else 'std::string'
            what = 'a string literal'
        elif _calls_LITERAL_INT.fullmatch(value) or _calls_LITERAL_FLOAT.fullmatch(value):
            got, what = 'number', 'a number'
        else:
            got = ('bool' if value in ('true', 'false') else 'char' if _calls_LITERAL_CHAR.fullmatch(value) else
                   unfit_type(value, a, want) if IDENT.fullmatch(value) else None)
            what = f'`{got}`'
        if got and (got == 'std::string') != (want == 'std::string'):
            return f"arg {number}: cannot pass {what} where `{want}` is expected"
    return None


def ambiguous_members(table):
    """kind -> {member: (first, second)} for a member a complete, non-virtual hierarchy reaches through two direct
    bases and the kind does not declare itself: `d.v` on `struct D : L, R`. A virtual base anywhere leaves
    the kind out (`d.v` compiles through `virtual B`). A field in one base and a method in the other are a third item
    in the value, True: there `d.size = 1` and `d.size()` compile."""
    reached_by = {}

    def reach(kind):
        """Every (member, is_method) `kind` provides; None for a virtual base, a cycle or an unread class."""
        if kind in reached_by:
            return reached_by[kind]
        reached_by[kind] = None  # what a cycle finds
        entry = table.get(kind)
        if entry is None or not entry['complete']:
            return None
        names = set(entry['own'])
        for base, virtual, _ in entry['bases']:
            more = None if virtual else reach(base)
            if more is None:
                return None
            names |= more
        reached_by[kind] = names
        return names
    out = {}
    for kind, entry in table.items():
        if len(entry['bases']) < 2 or not entry['complete'] or '<' in kind:
            continue
        reached = [(base, reach(base)) for base, virtual, _ in entry['bases'] if not virtual]
        if len(reached) != len(entry['bases']) or any(names is None for _, names in reached):
            continue
        own = {name for name, _ in entry['own']}
        found = {}
        for base, names in reached:
            for name, method in names:
                if name not in own:
                    found.setdefault(name, {}).setdefault(method, []).append(base)
        out[kind] = {name: (bases[0], bases[1], False) for name, by_kind in found.items() if len(by_kind) == 1
                     for bases in by_kind.values() if len(bases) > 1}
        # A base with both hides one of them, unless it is ambiguous itself.
        out[kind].update((name, (by_kind[True][0], by_kind[False][0], True)) for name, by_kind in found.items()
                         if len(by_kind) == 2 and not set(by_kind[True]) & set(by_kind[False]))
    return out


BUILTIN_OPERATION = re.compile(r"(?:\+\+|--|(?:[-+*/%]=?|[<>]=?|[=!]=)\s*\d[\w.]*)\s*(?:[;,)\]}:?]|&&|\|\|)")
TERNARY_TAIL = re.compile(r":\s*\d[\w.]*\s*;")
ASSIGNED_NAME = re.compile(r"\s*(?:(?:const|static)\s+)*(?:([A-Za-z_]\w*)\s+)?([A-Za-z_]\w*)\s*")
USING_IMPORT = re.compile(r"\busing\s+(?:namespace\b|[\w:\s]+;)")


def reads_value(unit, state, body, start, end, unbound, local_type):
    """Whether the operand at [start, end) in the function body (result type, name offset, end) is surely read, in the
    shapes confirmed with the compiler. Where it needs only an address it does not look for an ambiguous name:
    `&d.size`, `int32& r = d.size;`, an argument, operand or index that a `const int32&` may take. unbound(name) tells
    whether no local hides a function, local_type(name, offset) the type a local surely has."""
    text, (returns, head, body_end) = unit.text, body
    j, k = back_token(unit, start), skip_space(text, end, len(text))
    before, after = text[max(0, j):j + 1], text[k:k + 1]
    word = word_before(text, j)[0] if is_word(text, j) else ''
    if BUILTIN_OPERATION.match(text, k):
        return word == 'return' or text[max(0, j - 1):j + 1] in ('&&', '||') or before == ':' != text[j - 1] or (
            before == '=' and text[j - 1] not in '=!<>+-*/%&|^') or bool(before) and before in '(,;{}?['
    if before == '-':
        i = back_token(unit, j)
        return after == ';' and (text[i] in '=(' or is_word(text, i) and word_before(text, i)[0] == 'return')
    if before == '[':
        i = back_token(unit, j)
        name, at = word_before(text, i) if is_word(text, i) else ('', i)
        return after == ']' and bool(name) and own_name(text, at, i + 1) and (
            local_type(name, at) or '').startswith('std::vector')
    if before == '=' and after == ';' or before == '?' and TERNARY_TAIL.match(text, k):
        begin = statement_openers(text, start)[0]
        target = ASSIGNED_NAME.fullmatch(text, begin, text.find('=', begin))
        return target is not None and (target[1] or local_type(target[2], target.start(2))) in CONVERTED | {'auto'}
    if word:
        return word == 'return' and after == ';' and returns in CONVERTED and not any(
            a < start < b for a, b in lambda_ranges(text, head, body_end)) and '&' not in text[
                statement_openers(text, head)[0]:head]
    opener = j if before == '(' else enclosing(text, j - 1) if before == ',' else None
    if opener is None or opener < 0 or text[opener] != '(' or after not in (',', ')'):
        return False
    i = back_token(unit, opener)
    if not is_word(text, i):
        return opener == j and after == ')' and text[i:i + 1] in ('=', '(') and reads_value(
            unit, state, body, opener, k + 1, unbound, local_type)
    name, at = word_before(text, i)
    if name in ('if', 'while', 'switch'):
        return True
    count = sum(1 for _ in param_spans(text, opener + 1, start, call=True)) - 1
    sigs, statements = state['sigs'].get(name, ()), unit.statements()
    # A class or namespace around the call may have its own overload.
    around = statements[bisect.bisect_right(statements, head, key=lambda item: item[0]) - 1][1]
    return bool(sigs) and own_name(text, at, i + 1) and unbound(name) and name not in (state.get('api') or ()) and (
        head_params(around.lstrip())[0] is not None) and not text_index(text, USING_IMPORT.search) and all(
            len(types) > count and types[count] in CONVERTED for types in sigs)


EXPLICIT_CALL = re.compile(r"\s*<[^;{}()]*>\s*\(")


def rule_member(unit, state):
    """Find field or method access absent from an object's unambiguous declared struct type.

    Variables are scoped per function body, so equal names in separate functions do not interfere.
    """
    state = tables(unit, state)
    members, text = state["members"], unit.text
    out, classes, ambiguous, bodies = [], None, None, {}

    def one_binding(name, head, end, at):
        """Whether every position that may bind the receiver up to `at` is a declaration scope_types() reads."""
        if head not in bodies:
            bodies[head] = (name_sites(text, head, end), {}, {
                head + m.start(2) for m in TYPED_NAME.finditer(text[head:end]) if m[1] != 'auto'})
        sites, unread, read = bodies[head]
        if name not in unread:
            unread[name] = next((site for site in sites[name] if site not in read
                                 and name_role(unit, site, len(name)) == 'binding'), end)
        return unread[name] >= at

    def unfit_type(name, at, want):
        """The type every declaration of `name` in the body gives it at `at`, if surely one `want` cannot take."""
        kinds = scope.get(name, ())
        kind = next(iter(kinds)) if len(kinds) == 1 else None
        if kind not in CONVERTED if want == 'std::string' else kind != 'std::string':
            return None
        return local_type(name, at)

    def local_type(name, at):
        """The type every declaration of `name` in the body gives it at `at`, or None."""
        kinds = scope.get(name, ())
        if len(kinds) != 1 or name in state['file_scope'] or lambda_shadows(
                text, state, name, at) or not one_binding(name, head, end, at):
            return None
        sites, _, read = bodies[head]
        declared = [site for site in sites[name] if site in read and site < at]
        # A pointer, an array, or one declared in a block that has ended.
        if not declared or any(text[back_token(unit, site)] == '*' or text[
                skip_space(text, site + len(name), end)] in '[(' for site in declared) or not any(
                    same_block(text, site, at) for site in declared):
            return None
        return next(iter(kinds))

    def unbound(name):
        one_binding(name, head, end, end)
        return name not in scope and bodies[head][1][name] == end

    def report(at, message, missing=False, sure=True):
        """Discarded code outside a template is checked for missing members only."""
        if in_span(uninstantiated_spans(unit, state), at) or not sure and in_span(unchecked_spans(unit, state), at) or (
                not missing and any(a <= at < b for a, b, live in constexpr_arms(text) if live is False)):
            return
        out.append(Finding("member", *unit.at(unit.line_of(at)), message))

    for returns, _, head, start, end in state["bodies"]:
        scope = scope_types(text[head:end])
        for m in MEMBER_ACCESS.finditer(text, start, end):
            name, member = m.group(1), m.group(2)
            kinds = scope.get(name)
            if not kinds or len(kinds) != 1 or not own_name(text, m.start(), m.start() + len(name)):
                continue
            if text.startswith('::', skip_space(text, m.end(), end)):
                continue  # `d.L::v` names a base subobject
            kind = next(iter(kinds))
            explicit = EXPLICIT_CALL.match(text, m.end())
            at = explicit.end() if explicit else call_at(text, m.end())
            if '<' in kind:
                # A full specialisation replaces the primary's members: `A<int32> a; a.x`.
                classes = classes or class_table(unit)
                entry = classes.get(''.join(kind.split()))
                if not entry or not entry['complete'] or entry['bases'] or member in {n for n, _ in entry['own']}:
                    continue
            elif kind not in members:
                continue
            else:
                if ambiguous is None:
                    classes = classes or class_table(unit)
                    ambiguous = ambiguous_members(classes)
                if member in ambiguous.get(kind, {}):
                    first, second, mixed = ambiguous[kind][member]
                    if lambda_shadows(text, state, name, m.start(), receiver=True) or not one_binding(
                            name, head, end, m.start()) or mixed and (
                                at > 0 or not reads_value(
                                    unit, state, (returns, head, end), m.start(), m.end(), unbound, local_type)):
                        continue
                    how = 'declared by' if at > 0 or mixed else 'reachable through'
                    use = f"{kind}.{member}()" if at > 0 else f"{name}.{member}"
                    report(m.start(), f"`{use}` is ambiguous - `{member}` is {how} both `{first}` and `{second}`",
                           sure=not mixed)
                    continue
                if member in members[kind]:
                    if at > 0 and (what := own_method_problem(
                            unit, classes, kind, member, at, end, unfit_type)) and not lambda_shadows(
                                text, state, name, m.start(), receiver=True) and one_binding(
                                    name, head, end, m.start()):
                        report(m.start(), what, sure=False)
                    continue
            what, missing = inherited_problem(unit, classes, kind, member, at, end, unfit_type)
            if what and not lambda_shadows(text, state, name, m.start(), receiver=True) and one_binding(
                    name, head, end, m.start()):
                report(m.start(), what, missing, sure=' cannot pass `' not in what)
    return out + implicit_ambiguous_members(unit, state, classes)


def same_block(text, declared, at):
    """Whether no block open at `declared` has ended before `at`."""
    depth = 0
    for brace in BRACE.finditer(text, declared, at):
        depth += 1 if brace[0] == '{' else -1
        if depth < 0:
            return False
    return True


def implicit_ambiguous_members(unit, state, classes):
    """`return v;` in an inline method of D where `v` is ambiguous: the compiler reads it as `this->v`. Any
    position in the method that might bind the name hides the member, so the method is skipped."""
    text, out = unit.text, []
    if not re.search(r"\b(?:struct|class)\s+\w+\s*:[^;{]*,", text):
        return out
    classes = classes or class_table(unit)
    ambiguous = {kind: same for kind, names in ambiguous_members(classes).items()
                 if (same := {name: bases for name, bases in names.items() if not bases[2]})}
    # An ambiguous name compiles in code that is never instantiated or discarded.
    dead = [(start, end) for start, end, live in constexpr_arms(text) if live is False]
    if not ambiguous:
        return out
    spans = {}
    for offset, statement in unit.statements():
        head = statement.lstrip()
        kind = TYPE_BODY.match(head)
        if kind and kind[1] in ambiguous:
            at = offset + len(statement) - len(head)
            spans[kind[1]] = (at, at + len(head))
    for _, fn, head, start, end in state["bodies"]:
        owner = next((kind for kind, (a, b) in spans.items() if a < head < b), None)
        if owner is None:
            continue
        seen = set()
        for member, bases in ambiguous[owner].items():
            sites = [m for m in re.compile(rf"(?<!\w){member}(?!\w)").finditer(text, head, end)]
            if any(name_role(unit, m.start(), len(member)) == 'binding' for m in sites):
                continue
            for m in sites:
                if m.start() < start or any(a <= m.start() < b for a, b in dead):
                    continue
                explicit = text[max(0, m.start() - 8):m.start()].rstrip().endswith("this->")
                if (not explicit and name_role(unit, m.start(), len(member)) != 'use') or call_at(text, m.end()) > 0:
                    continue
                file, line = unit.at(unit.line_of(m.start()))
                if (file, line, member) not in seen:
                    seen.add((file, line, member))
                    out.append(Finding("member", file, line, f"`this->{member}` is ambiguous - `{member}` is reachable "
                                                             f"through both `{bases[0]}` and `{bases[1]}`"))
    return out


def rule_type_literal(unit, state):
    """The slice of type-mismatch that needs no inference: a string LITERAL where a numeric type is declared or
    returned, and a bare number but 0 where a `std::string` is. Read off the unmasked source, and only when the whole
    initializer or return is the one literal - `int64 n = "7"[0];` is an expression, not this."""
    state = tables(unit, state)
    out = []
    for i, line in enumerate(unit.src):
        if "=" not in line:
            continue
        m = STR_INIT.match(line) or NUM_INIT.match(line)
        if not m or _dexpr_zero.fullmatch(m[3]):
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
        nested = None
        for i in range(unit.line_of(start), unit.line_of(end) + 1):
            m = RET_STR.match(unit.src[i]) if numeric else RET_NUM.match(unit.src[i])
            if not m or _dexpr_zero.fullmatch(m[1]):
                continue
            if nested is None:
                nested = lambda_ranges(unit.text, start, end)
            if any(a < unit.starts[i] + m.start(1) < b for a, b in nested):
                continue
            file, where = unit.at(i)
            got, want = ("std::string", ret) if numeric else ("int64", "std::string")
            out.append(Finding("type-literal", file, where,
                               f"no viable conversion from `{got}` to `{want}` - `{name}()` returns `{want}`"))
    return out


ANY_TYPE_DECL = re.compile(r"\b(?:struct|class|union|using)\s+(?!(?:enum|class|struct|namespace)\b)([A-Za-z_]\w*)"
                           r"(?=\s*(?:[:{;=]))|\benum(?:\s+(?:class|struct))?\s+(?!(?:class|struct)\b)([A-Za-z_]\w*)(?=\s*[:{;])")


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
    out, anywhere = [], {}
    for i, found in enumerate(unit.line_uses()):
        if not found:
            continue
        file, at = unit.at(i)
        for name in found[::2]:
            declared = types.get((file, name))
            if declared is None or at >= declared:
                continue
            if not anywhere:
                # A namespace or a type above may declare its own type of that name.
                for m in reversed(list(ANY_TYPE_DECL.finditer(unit.text))):
                    anywhere[m[1] or m[2]] = unit.line_of(m.start())
            if anywhere.get(name, len(unit.lines)) <= i:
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
        'switch': rule_switch,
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
    readers = {'undeclared', 'type-order'}.intersection(rules)
    for name in rules:
        rule = rule_functions.get(name)
        if rule is None:
            raise ValueError(f"unknown rule: {name}")
        out.extend(rule(unit, state))
        readers.discard(name)
        if not readers:
            unit.used = None  # 8 MB on a 107k-line bundle, read by these two rules only
    if 'arity' in rules or 'member' in rules:
        out.extend(user_receiver_findings(unit, state, rules))
    if any(f.rule in UNCHECKED_RULES for f in out):
        unchecked = unchecked_lines(unit)
        out = [f for f in out if f.rule not in UNCHECKED_RULES or (f.file, f.line) not in unchecked]
    if 'stmt' in rules and 'undeclared' in rules:
        # `stmt` already reports U"a" as an unsupported prefix; the name U is not a second error.
        prefixed = unsupported_prefixes(unit, state)
        out = [f for f in out if f.rule != 'undeclared' or not f.offsets or not set(f.offsets) <= prefixed.keys()]
    out.sort(key=lambda finding: (finding.file, finding.line, finding.rule, finding.message))
    _TEXT_INDEXES.clear()  # --deep's analysis runs after the rules without the text indexes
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
_calls_SPACE = re.compile(r"\s+")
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
    value = _calls_SPACE.sub("", type_name or "")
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
        body_end = parse_flow_statement(text, cond_close + 1, end, flow=False)[0]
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
    for fn in lambda_definitions(text, start, end):
        for capture in fn.captures:
            events.append((fn.body, _calls_EVENT_DECL, "decl", capture["name"], None))
        for param in fn.params:
            kind = _calls_declared_kind(param["type"], param["indirect"], aliases, known)
            events.append((fn.body, _calls_EVENT_DECL, "decl", param["name"], kind))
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
    template_or_namespace = span_index(template_or_namespace)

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
            if line_index in blocked_lines or in_span(template_or_namespace, match.start()):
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
        for brace in BRACE.finditer(unit.text, start + 1, end):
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
            arguments, literal = [], []
            for left, right in call.spans:
                inferred = _calls_infer(unit.text[left:right], source[left:right], scopes,
                                  global_types, aliases, types)
                if inferred is None:
                    arguments = []
                    break
                arguments.append(inferred)
                value = _calls_strip_parens(source[left:right])
                # A string literal converts to `bool` and a literal 0 to a string; no other value of their types does.
                literal.append(("bool",) if _calls_LITERAL_STRING.fullmatch(value) else
                               _calls_STRING if _dexpr_zero.fullmatch(value) else ())
            if len(arguments) != len(call.spans):
                continue

            decisions = []
            for signature in call.overloads:
                relation = ["yes" if _calls_canonical(parameter.type, aliases) in also
                            else _calls_compatible(argument, parameter.type, aliases, types)
                            for argument, parameter, also in zip(arguments, signature.params, literal)]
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


def _intrinsics_lookup(name, scopes, globals_):
    for scope in reversed(scopes):
        if name in scope:
            return scope[name]
    values = globals_.get(name, ())
    concrete = {value for value in values if value in _intrinsics_BUILTINS}
    return next(iter(concrete)) if len(concrete) == 1 else None


def _intrinsics_explicit_type(value):
    """The type of a fully consumed explicit cast/construction, or None."""
    for pattern in (_intrinsics_CAST_HEAD, _intrinsics_CONSTRUCT_HEAD):
        match = pattern.match(value)
        if match and matching_bracket(value, match.end() - 1, "(", ")") == len(value) - 1:
            return match.group(1)

    match = _intrinsics_C_CAST_HEAD.match(value)
    if not match:
        return None
    operand = value[match.end():].strip()
    if _intrinsics_CAST_ATOM.fullmatch(operand):
        return match.group(1)
    if operand.startswith("(") and matching_bracket(operand, 0, "(", ")") == len(operand) - 1:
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
    """(offset, name, kind) of every statement declaration and its comma declarators, sorted by offset.

    A function head (`name(`) cannot have a same-statement comma declarator, so
    further_declarations() is not asked about one.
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
            if line_index in blocked_lines or in_span(template_ranges, match.start()):
                continue
            spans = _calls_split_args(text, open_at, close_at)
            if spans is None or len(spans) != 2:
                continue
            found.append((match.start(), origin, name, tuple(spans), line_index))
    return found


def _intrinsics_uncertain_body(text, name_at, start, type_ranges):
    """Methods can resolve bare identifiers to members, which this rule does not type."""
    lefts, rights = type_ranges
    k = bisect.bisect_left(lefts, start) - 1     # the last span opening strictly before start
    if k >= 0 and start < rights[k]:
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
    template_ranges = span_index(template_ranges)
    blocked_lines = _intrinsics_directive_lines(unit)

    type_ranges = []
    for offset, statement in unit.statements():
        if TYPE_BODY.match(statement.lstrip()):
            type_ranges.append((offset, offset + len(statement)))
    type_ranges = span_index(type_ranges)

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
        for brace in BRACE.finditer(text, start + 1, end):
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


def _api_load_members():
    return _api_member_catalog((
        ("Enma", _ENMA_API_MEMBER_ARITIES, _ENMA_API_RESULT_TYPES),
        ("Perception", _PERCEPTION_API_MEMBER_ARITIES, _PERCEPTION_API_RESULT_TYPES),
    ))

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


def _api_checked_ranges(label, ranges):
    if not isinstance(ranges, tuple) or not ranges:
        raise ValueError(f"{label} must be a non-empty tuple of ranges")
    for item in ranges:
        if not isinstance(item, tuple) or len(item) != 2:
            raise ValueError(f"{label} has invalid range {item!r}")
        lo, hi = item
        if (isinstance(lo, bool) or not isinstance(lo, int) or lo < 0 or
                (hi is not None and (isinstance(hi, bool) or not isinstance(hi, int) or hi < lo))):
            raise ValueError(f"{label} has invalid range {item!r}")
    return tuple(dict.fromkeys(ranges))


def _api_member_catalog(catalogs):
    """Union member overloads, but retain only unanimous factory result types."""
    members, results = {}, {}
    for label, arities, factories in catalogs:
        if not isinstance(arities, dict):
            raise ValueError(f"{label}.MEMBER_ARITIES must be a dict")
        if not isinstance(factories, dict):
            raise ValueError(f"{label}.RESULT_TYPES must be a dict")
        for key, ranges in arities.items():
            owner, _, method = key.partition('.') if isinstance(key, str) else ('', '', '')
            if not _api_CATALOG_NAME.fullmatch(owner) or not _api_NAME.fullmatch(method):
                raise ValueError(f"{label}.MEMBER_ARITIES has invalid member name {key!r}")
            clean = _api_checked_ranges(f"{label}.MEMBER_ARITIES[{key!r}]", ranges)
            members[key] = tuple(dict.fromkeys(members.get(key, ()) + clean))
        for name, owner in factories.items():
            if (not isinstance(name, str) or not _api_CATALOG_NAME.fullmatch(name) or
                    not isinstance(owner, str) or not _api_CATALOG_NAME.fullmatch(owner)):
                raise ValueError(f"{label}.RESULT_TYPES has invalid mapping {name!r}: {owner!r}")
            results.setdefault(name, set()).add(owner)
    return members, {name: next(iter(types)) for name, types in results.items() if len(types) == 1}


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
    while cursor >= 0 and text[cursor].isspace():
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
    if '...' in body:
        # A top-level expansion may supply zero or more arguments. Packs inside
        # nested calls and sizeof...(Ts) don't change this call's count.
        depth = packs = 0
        for token in re.finditer(r'[][(){}]|\.\.\.(?=\s*(?:,|$))', body):
            if token[0] == '...':
                if not depth:
                    packs += 1
            else:
                depth += 1 if token[0] in '([{' else -1
        if packs:
            return max(0, min(plain, angled) - packs), None
    return min(plain, angled), max(plain, angled)


def _api_range_intersects(got_lo, got_hi, want_lo, want_hi):
    return (want_hi is None or got_lo <= want_hi) and (got_hi is None or want_lo <= got_hi)


def _api_render_range(lo, hi):
    if hi is None:
        return f"at least {lo}"
    return str(lo) if lo == hi else f"{lo} to {hi}"


def _api_message(name, ranges, got_lo, got_hi):
    got = _api_render_range(got_lo, got_hi)
    if got_hi is not None and got_lo != got_hi:
        got += ' possible'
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


_api_MEMBER_CALL = re.compile(r"\b([A-Za-z_]\w*)\s*\.\s*([A-Za-z_]\w*)\s*\(")
_api_QUALIFIED = r"[A-Za-z_]\w*(?:\s*::\s*[A-Za-z_]\w*)*"
_api_DECL_PREFIX = r"\s*(?:(?:const|constexpr|static|mutable|volatile)\s+)*"
_api_TYPE_ARGS = r"(?P<args>\s*<[\w:,*&\s<>]+>)?"
_api_DECL_NAME = r"(?P<name>[A-Za-z_]\w*)\s*(?=$|[()=;,\[{:])"
_api_RECEIVER_DECL = re.compile(_api_DECL_PREFIX + r"(?P<type>" + _api_QUALIFIED + r")" + _api_TYPE_ARGS +
                            r"(?:\s+const)?(?:(?P<ref>\s*[*&]+\s*)|\s+)" + _api_DECL_NAME)
_api_DECLTYPE_HEAD = re.compile(_api_DECL_PREFIX + r"decltype\s*\(")
_api_DECLTYPE_NAME = re.compile(r"(?:\s*const\b)?\s*[*&]*\s*" + _api_DECL_NAME)
_api_CAPTURE_END = re.compile(r"\]\s*(?:<[\w,\s.]+>\s*)?")
_api_FACTORY = re.compile(r"=\s*(" + _api_QUALIFIED + r")\s*\(")
_api_TYPE_ALIAS = re.compile(r"\s*using\s+([A-Za-z_]\w*)\s*=\s*(" + _api_QUALIFIED + r")" + _api_TYPE_ARGS + r"\s*;?\s*")
_api_TYPE_SHADOW = re.compile(r"\b(?:struct|class|enum|union|typename)\s+([A-Za-z_]\w*)"
                          r"|\bnamespace\s+([A-Za-z_]\w*)\s*(?=[={]|::)"
                          r"|\busing\s+([A-Za-z_]\w*)\s*=|\btypedef\s+[^;{}]*?\b([A-Za-z_]\w*)\s*;")
_api_LOCAL_IMPORT = re.compile(r"\busing\s+(?:[A-Za-z_]\w*\s*::\s*)+([A-Za-z_]\w*)\s*;")
_api_CONTROL_DECL = re.compile(r"\b(?:for|catch|if|while|switch)\s*\(")
_api_BINDINGS = re.compile(r"\bauto\s*&*\s*(?:\(([^)]*)\)|\[([^\]]*)\])")
_api_EMPTY_ARG = re.compile(r"^\s*,|,\s*(?:,|$)")
_api_CHAIN = re.compile(r"\s*\.\s*([A-Za-z_]\w*)\s*\(")


def _api_clear_receiver_args(args):
    return not args or (args.count('<') <= 32 and _api_clear_template_arguments(args.strip()[1:-1]))


def _api_receiver_catalog(unit, bodies, owners, catalog, results, macros, bare_shadows):
    """Spelling -> canonical key. Never choose between competing imports."""
    blocked = {}
    for match in _api_TYPE_SHADOW.finditer(unit.text):
        name = next(filter(None, match.groups()))
        blocked[name] = blocked.get(name, 0) + 1
    namespaces, named, aliases, count = set(), {}, {}, 0
    terminals = {key.rsplit('::', 1)[-1] for key in results}
    defined = {_api_qualified_name(unit.text, head, name)[0] for _, name, head, _, _ in bodies if name in terminals}
    for _, statement in unit.statements():
        if match := _api_USING_NAMESPACE.fullmatch(statement):
            namespaces.add('::'.join(_api_NAME.findall(match[1])))
        elif match := _api_USING_NAME.fullmatch(statement):
            named.setdefault(match[2], set()).add('::'.join(_api_NAME.findall(match[1])))
        elif match := _api_TYPE_ALIAS.fullmatch(statement):
            if _api_clear_receiver_args(match['args']):
                aliases[match[1]] = '::'.join(_api_NAME.findall(match[2]))
            continue
        else:
            # Qualified prototypes have no body and are absent from the bare-name table.
            if statement.rstrip().endswith(')') and (call := _api_CALL_HEAD.search(statement)):
                if call[1] in terminals:
                    defined.add(_api_qualified_name(statement, call.start(), call[1])[0])
            continue
        count += 1
    # A local directive or multiple wildcard imports can hide an otherwise unique name.
    # Even an opaque alias only shadows its own name, already tracked in blocked.
    imports = re.findall(r'\busing\b(?!\s+[A-Za-z_]\w*\s*=)', unit.text)
    safe_imports = len(namespaces) <= 1 and count == len(imports)
    if not safe_imports:
        for name in _api_LOCAL_IMPORT.findall(unit.text):
            blocked[name] = blocked.get(name, 0) + 1

    def visible(keys, shadows):
        out = {}
        for key in keys:
            namespace, _, tail = key.rpartition('::')
            parts = key.split('::')
            if parts[0] in blocked or macros.intersection(parts):
                continue
            if namespace or (key not in shadows and key not in named and
                             not any(ns + '::' + key in keys for ns in namespaces)):
                out[key] = key
            if not safe_imports or not namespace or tail in blocked or tail in shadows or tail in keys:
                continue
            choices = set(named.get(tail, ()))
            choices.update(ns + '::' + tail for ns in namespaces)
            if choices == {key}:
                out[tail] = key
        return out

    types = visible(owners, ())
    for alias, spelling in aliases.items():
        key = types.get(spelling)
        if (key in owners and spelling not in aliases and blocked.get(alias) == 1 and alias not in macros
                and alias not in named and alias not in owners):
            types[alias] = key
    factories = {name: (results[key], catalog[key]) for name, key in visible(catalog, bare_shadows).items()
                 if key in results and key not in defined and results[key] in types}
    return types, factories


def _api_member_bounds(body, macros):
    if ';' in body or '#' in body or _api_EMPTY_ARG.search(body) or (macros and macros.intersection(_api_NAME.findall(body))):
        return None
    return _api_argument_bounds(body)


def _api_local_decl(text, start, end):
    decl = _api_RECEIVER_DECL.match(text, start, end)
    if decl and (decl['type'] == 'auto' or decl['type'] not in NOT_A_TYPE):
        return decl
    if head := _api_DECLTYPE_HEAD.match(text, start, end):
        close = matching_bracket(text, head.end() - 1, '(', ')', end)
        if close < end:
            return _api_DECLTYPE_NAME.match(text, close + 1, end)
    return None


def _api_receiver_type(decl, text, end, types, factories, macros):
    if decl.re is _api_DECLTYPE_NAME:
        return None
    if '*' in (decl['ref'] or '') or text[decl.end():decl.end() + 1] in ('[', '('):
        return None
    args = decl['args']
    if not _api_clear_receiver_args(args):
        return None
    kind = '::'.join(_api_NAME.findall(decl['type']))
    if kind != 'auto':
        return types.get(kind)
    # The complete initializer must be one catalogued free call, not a prefix
    # of a conditional, a method chain or another expression.
    call = _api_FACTORY.match(text, decl.end(), end)
    if not call or args or 'auto' in macros:
        return None
    factory = factories.get('::'.join(_api_NAME.findall(call[1])))
    if not factory:
        return None
    close = paren_end(text, call.end())
    if close >= end or not text.startswith(';', skip_space(text, close + 1, end)):
        return None
    owner, ranges = factory
    bounds = _api_member_bounds(text[call.end():close], macros)
    if bounds and any(_api_range_intersects(*bounds, lo, hi) for lo, hi in ranges):
        return owner
    return None


def _api_member_text(unit):
    """Keep offsets, but never bind a declaration in a directive or its continuation. One string per unit: a second
    copy would build its own bracket index."""
    return text_index(unit.text, _api_member_view)


def _api_member_view(text):
    if '#' not in text:
        return text
    lines, continued, brackets = [], False, False
    for line in text.split('\n'):
        directive = continued or line.lstrip().startswith('#')
        if directive:
            brackets = brackets or BRACKET.search(line) is not None
        lines.append(' ' * len(line) if directive else line)
        continued = directive and line.rstrip().endswith('\\')
    view = '\n'.join(lines)
    if not brackets:
        same_brackets(view, text)  # a flattened bundle's directives are `#line` marks
    return view


def _api_member_sites(unit, bodies, members, results, catalog, macros, bare_shadows):
    """Resolve direct local/parameter receivers, keyed by the member's source offset."""
    if not members:
        return {}
    owners, methods = zip(*(key.split('.') for key in members))
    methods = set(methods) - macros
    types, factories = _api_receiver_catalog(unit, bodies, set(owners), catalog, results, macros, bare_shadows)
    text, sites = _api_member_text(unit), {}
    for _, _, head, start, end in bodies:
        calls = [m for m in _api_MEMBER_CALL.finditer(text, start + 1, end)
                 if m[2] in methods and m[1] not in macros and _api_own_api_name(text, m.start(), m.end(1))
                 and not _api_looks_like_declaration(text, unit.starts[unit.line_of(m.start())], m.start())]
        if not calls or not _api_balanced_arguments(text[start:end + 1]):
            continue
        targets = {m[1] for m in calls}
        parameters = {}
        opening = text.find('(', head, start) + 1
        if not opening:
            continue
        for part in split_params(text[opening:paren_end(text, opening)]):
            decl = _api_RECEIVER_DECL.match(part)
            if decl and decl['name'] in targets:
                name = decl['name']
                kind = _api_receiver_type(decl, part, len(part), types, {}, macros)
                parameters[name] = None if name in parameters else kind

        # Synthetic scopes can close on the first character of the next call.
        leave, enter, bind, invoke = range(4)
        events = [(m.start(), invoke, m[1], m) for m in calls]
        for token in SEPARATOR_BRACE_OR_SEMICOLON.finditer(text, start, end):
            if token.start() != start and token[0] != ';':
                events.append((token.start(), enter if token[0] == '{' else leave, '', None))
            decl = _api_local_decl(text, token.end(), end)
            if not decl:
                continue
            name = decl['name']
            if name in targets:
                kind = _api_receiver_type(decl, text, end, types, factories, macros)
                events.append((decl.start('name'), bind, name, kind))
            if text[decl.end()] != ';':
                for extra, at in further_declarations(text, decl.end()):
                    if extra in targets and at < end:
                        events.append((at, bind, extra, None))
        for binding in _api_BINDINGS.finditer(text, start, end):
            for name in targets.intersection(_api_NAME.findall(binding[1] or binding[2] or '')):
                events.append((binding.start(), bind, name, None))
        for control in _api_CONTROL_DECL.finditer(text, start, end):
            decl = _api_local_decl(text, control.end(), end)
            if not decl:
                continue
            close = paren_end(text, control.end())
            names = {decl['name']}
            if decl.end() < close:
                names.update(name for name, at in further_declarations(text, decl.end()) if at < close)
            if names.intersection(targets):
                flow = close + 1 if control[0].startswith('catch') else control.start()
                stop = parse_flow_statement(text, flow, end, flow=False)[0]
                events.extend(((control.start(), enter, '', None), (stop, leave, '', None)))
                events.extend((decl.start('name'), bind, name, None) for name in names)
        # The empty binding stops lookup across captures and macro expansions.
        # Start at the closing bracket: init-captures may contain expressions,
        # and a lambda need not have a parameter list at all.
        for capture in _api_CAPTURE_END.finditer(text, start + 1, end):
            tail = capture.end()
            if tail < end and text[tail] == '(':
                tail = matching_bracket(text, tail, '(', ')', end) + 1
            if tail < end:
                left = LAMBDA_BODY_TAIL.match(text, tail, end).end()
                if left < end and text[left] == '{':
                    events.append((left, bind, '', None))
        if macros:
            for call in CALL_HEAD.finditer(text, start, end):
                if call[1] in macros:
                    events.extend(((call.start(), enter, '', None), (call.start(), bind, '', None),
                                   (paren_end(text, call.end()), leave, '', None)))

        scopes = [parameters]
        for _, event, name, value in sorted(events, key=lambda item: item[:2]):
            if event == leave:
                if len(scopes) == 1:
                    break
                scopes.pop()
            elif event == enter:
                scopes.append({})
            elif event == bind:
                scope = scopes[-1]
                scope[name] = None if name in scope else value
            else:
                owner = next((scope.get(name) for scope in reversed(scopes) if name in scope or '' in scope), None)
                if owner and (key := owner + '.' + value[2]) in members:
                    sites[value.start(2)] = key
    return sites


# Additional receiver checks never add names to the free-call or explicit API tables.
RECEIVER_ACCESS = re.compile(r'\b' + MEMBER_ACCESS.pattern)
RECEIVER_UNSAFE = re.compile(r'\b(?:namespace|using|struct|class|enum|union|typename|typedef|template)\b|\[|(?<!:):(?!:)')
STD_CONSTRUCTOR = re.compile(r'=\s*(std\s*::\s*[A-Za-z_]\w*)' + _api_TYPE_ARGS + r'\s*\(')


def direct_receiver(decl, text, end):
    if decl['args'] or '*' in (decl['ref'] or '') or text[decl.end():decl.end() + 1] in ('[', '('):
        return None
    if decl['type'] != 'auto':
        return decl['type'] if IDENT.fullmatch(decl['type']) else None
    call = STD_CONSTRUCTOR.match(text, decl.end(), end)
    if call and _api_clear_receiver_args(call['args']):
        close = paren_end(text, call.end())
        if close < end and text.startswith(';', skip_space(text, close + 1, end)):
            return '::'.join(IDENT.findall(call[1]))
    return None


def local_member_sites(unit, bodies):
    """Prove a unique binding in a simple function. Any non-dot occurrence might be a declaration."""
    text = _api_member_text(unit)
    macros = set(_api_MACRO.findall(unit.text))
    functions = {body[2]: body for i, body in enumerate(bodies)
                 if i + 1 == len(bodies) or bodies[i + 1][2] >= body[4]}
    if any(first_word(statement.lstrip()) == 'using' for _, statement in unit.statements()):
        return
    for offset, statement in unit.statements():
        # Only top-level functions: namespace, type and nested bodies have their own lookup rules.
        head = statement.lstrip()
        fn = FUNC_DEF.match(head)
        if (not fn or RECEIVER_UNSAFE.search(statement) or _api_CONTROL_DECL.search(statement)
                or discarded_possible(statement)):
            continue
        name_at = offset + len(statement) - len(head) + fn.start(2)
        body = functions.get(name_at)
        if not body:
            continue
        _, _, _, start, end = body
        calls = [m for m in RECEIVER_ACCESS.finditer(text, start + 1, end)
                 if m[1] not in macros and m[2] not in macros and _api_own_api_name(text, m.start(), m.end(1))]
        if not calls:
            continue
        opening = text.find('(', name_at, start) + 1
        close = paren_end(text, opening)
        # Upper bound, not a scope simulation: this counts even unfamiliar declarations, before or after the use.
        uses = {m.start() for m in calls}
        unique = {}
        for word in IDENT.finditer(text, opening, end):
            if word.start() not in uses:
                unique[word[0]] = word.start() if word[0] not in unique else None
        owners = {}
        for a, b in param_spans(text, opening, close):
            if decl := _api_RECEIVER_DECL.match(text, a, b):
                owners[decl.start('name')] = direct_receiver(decl, text, b)
        depth = 0
        for token in SEPARATOR_BRACE_OR_SEMICOLON.finditer(text, start, end):
            depth += (token[0] == '{') - (token[0] == '}')
            if depth != 1:
                continue
            decl = _api_RECEIVER_DECL.match(text, token.end(), end)
            if not decl:
                continue
            owner = direct_receiver(decl, text, end)
            owners[decl.start('name')] = owner
            if PLAIN_DECLARATORS.match(text, decl.end(), end):
                for _, at in further_declarations(text, decl.end()):
                    owners[at] = owner
        for m in calls:
            at = unique.get(m[1])
            if at is not None and at < m.start() and (owner := owners.get(at)) and owner not in macros:
                if owner not in unique or unique[owner] is not None:
                    yield m, owner


def receiver_sites(unit, state):
    if 'receiver_sites' not in state:
        state['receiver_sites'] = list(local_member_sites(unit, tables(unit, state)['bodies']))
    return state['receiver_sites']


def user_receiver_findings(unit, state, rules):
    """A separate inventory for method arities, scalar fields and names confined to method parameters."""
    sites = [(m, owner) for m, owner in receiver_sites(unit, state) if owner in state['members']]
    if not sites:
        return
    needed = {owner for _, owner in sites} - set(re.findall(r'\b(\w+)\s*::', unit.text))
    numeric = _calls_NUMERIC - set(re.findall(r'\b(?:struct|class|enum|using)\s+(\w+)', unit.text))
    for alias in re.findall(r'\b(?:delegate|typedef)\b[^;{}]*', unit.text):
        numeric = numeric.difference(IDENT.findall(alias))
    methods, opaque, fields, params, names = {}, set(), set(), set(), set()
    for _, statement in unit.statements():
        head = statement.lstrip()
        kind = TYPE_DEFINITION.match(head)
        if not kind or kind[1] not in needed or ':' in kind[0]:
            continue
        owner = kind[1]
        if re.search(r'\)[^;{}]*,', head):
            continue
        for _, part in split_statements(head[kind.end():-1]):
            part = part.lstrip()
            if access := ACCESS_LABEL.match(part):
                part = part[access.end():]
            name, args = head_params(part)
            if not name:
                names.update((owner, word[0]) for word in identifiers(part))
                opaque.update((owner, fn[1]) for fn in CALL_HEAD.finditer(part))
                field = PARAM_DECL.match(part)
                if field and not field['indirect'] and field['type'] in numeric:
                    fields.add((owner, field['name']))
                    fields.update((owner, extra) for extra in further_names(part, field.end()))
                continue
            key = owner, name
            names.add(key)
            params.update((owner, p['name']) for arg in split_params(args) if (p := PARAM_DECL.match(arg)))
            if ambiguous_defaults(args):
                opaque.add(key)
            else:
                methods.setdefault(key, set()).add((0, 0) if args.strip() == 'void' else arity_of(args))

    text, seen = unit.text, set()
    for m, owner in sites:
        key = owner, m[2]
        at = call_at(text, m.end())
        file, line = unit.at(unit.line_of(m.start()))
        if 'member' in rules and ((key in params and key not in names) or (key in fields and at > 0)):
            what = f'method `{m[2]}()`' if at > 0 else f'field `{m[2]}`'
            yield Finding('member', file, line, f'no {what} on type `{owner}`')
        if 'arity' not in rules or at < 0 or key not in methods or key in opaque:
            continue
        fewest, most = call_arity(text[at:paren_end(text, at)])
        counts = methods[key]
        if any((hi is None or fewest <= hi) and (most is None or most >= lo) for lo, hi in counts):
            continue
        message = arity_message(owner + '.' + m[2], counts, arity_text(fewest, most))
        if (file, line, message) not in seen:
            seen.add((file, line, message))
            yield Finding('arity', file, line, message)


def check_api_arity(unit, state):
    """Yield provable catalogued API arity mismatches.

    Calls are checked only when their spelling resolves uniquely to a catalog
    entry. Bare names declared anywhere by user code, macro terminal names,
    unknown receivers, unknown namespaces, declarations and malformed calls fail open.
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
    bare_shadows.update(name for _, name, _, _, _ in bodies)
    bare_shadows.update(decl['name'] for decl in ACCESS_METHOD.finditer(text))
    qualified_shadows = _api_qualified_shadows(unit, catalog, bodies)
    namespaces, named_imports = _api_global_imports(unit, catalog)
    body_heads = {head for _, _, head, _, _ in bodies}
    members, results = _api_load_members()
    sites = _api_member_sites(unit, bodies, members, results, catalog, macros, bare_shadows)
    auto_sites = {}
    if not {'auto', 'std'}.intersection(macros) and not re.search(r'\bnamespace\s+std\b', text):
        for m, owner in receiver_sites(unit, state):
            key = owner + '.' + m[2]
            if owner.startswith('std::') and key in members:
                auto_sites[m.start(2)] = key
    owners = {key.split('.')[0] for key in members}
    chain_sites, seen = {}, set()

    for match in _api_CALL_HEAD.finditer(text):
        terminal = match.group(1)
        member = sites.get(match.start()) or auto_sites.get(match.start()) or chain_sites.get(match.start())
        if member:
            spelling = display = member
            ranges = members[member]
        else:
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
        if not member and _api_looks_like_declaration(text, unit.starts[line_index], chain_start):
            continue
        opening = _api_call_open(text, match.end(), spelling)
        if opening is None:
            continue
        close = paren_end(text, opening + 1)
        if close == len(text):
            continue
        # `factory(...).method(` reads the documented result of a uniquely resolved call.
        if member:
            owner = _PERCEPTION_API_MEMBER_RESULT_TYPES.get(member)
        elif display == spelling and display not in named_imports and not any(
                namespace + "::" + terminal in catalog for namespace in namespaces):
            owner = results.get(spelling)
        else:
            owner = None
        chained = owner in owners and _api_CHAIN.match(text, close + 1)
        if chained and chained[1] not in macros:
            if owner + "." + chained[1] in members:
                chain_sites[chained.start(1)] = owner + "." + chained[1]
            elif owner in _PERCEPTION_API_CLOSED_TYPES:
                file, line = unit.at(unit.line_of(chained.start(1)))
                if (file, line, owner, chained[1]) not in seen:
                    seen.add((file, line, owner, chained[1]))
                    yield file, line, f"no method `{chained[1]}()` on type `{owner}`"
        body = text[opening + 1:close]
        bounds = _api_member_bounds(body, macros) if member else _api_argument_bounds(body)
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

# ---- macro definitions and expansion ----------------------------------------

# ---- preprocessing tokens and macro expansion ----------------------------

_ppm_id = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
_ppm_space = re.compile(r"[ \t\v\f\r\n]+")
_ppm_digits = re.compile(r"[A-Za-z_0-9.]+")
_ppm_raw = re.compile(r'(?:u8|[uUL])?R"')
_ppm_quote = re.compile(r'''(?:u8|[uUL])?["']''')
_ppm_unsupported_prefix = re.compile(r'''(u8|u|U)(?=["'])''')
_ppm_ops = frozenset("""
    ... <=> <<= >>= ->* ## :: .* -> => ++ -- && || == != <= >= << >>
    += -= *= /= %= &= |= ^=
""".split())
# Plain spacing and one name or punctuator, split as _ppm_end splits it: never a literal, a number or a comment.
_ppm_simple = re.compile(
    r"""([ \t\v\f\r\n]*)((?!(?:u8|[uUL])?R"|(?:u8|[uUL])?["'])[A-Za-z_][A-Za-z_0-9]*|"""
    + "|".join(re.escape(op) for op in sorted(_ppm_ops, key=lambda op: (-len(op), op)))
    + r"""|[{}()\[\];,?:~!%^&*+\-=<>|#]|\.(?![0-9])|/(?![/*]))""")
_ppm_builtins = frozenset(('__LINE__', '__FILE__', '__COUNTER__', '__DATE__', '__TIME__'))
_ppm_variadic = ('__VA_ARGS__', '__VA_OPT__')
_ppm_input_limit = 8 << 20
_ppm_token_limit = 1_000_000
_ppm_output_limit = 8 << 20


class _PPMError(ValueError):
    def __init__(self, message, line=None):
        super().__init__(message)
        self.line = line


@dataclass(slots=True)
class _PPMToken:
    text: str
    gap: str
    line: int
    hide: frozenset = frozenset()


def _ppm_end(text, i, line):
    """Longest preprocessing token. In particular 1w and 0xe+1 are indivisible."""
    c = text[i]
    n = len(text)
    if c in 'LuUR\'"':
        raw = _ppm_raw.match(text, i)
        quote = _ppm_quote.match(text, i)
        if raw:
            start = raw.end()
            opening = text.find('(', start, start + 17)
            if opening < 0 or any(ch in ' )\\\t\r\n\v\f"' for ch in text[start:opening]):
                raise _PPMError('malformed raw string literal', line)
            closing = ')' + text[start:opening] + '"'
            end = text.find(closing, opening + 1)
            if end < 0:
                raise _PPMError('unterminated raw string literal', line)
            end += len(closing)
        elif quote:
            end = quote.end()
            delim = text[end - 1]
            while end < n and text[end] != delim:
                if text[end] == '\\':
                    end += 1
                if end >= n or text[end] in '\r\n':
                    break
                end += 1
            if end >= n or text[end] != delim:
                raise _PPMError('unterminated string or character literal', line)
            end += 1
        if raw or quote:
            if end < n and text[end] == '_':
                return _ppm_id.match(text, end).end()
            return end
    m = _ppm_id.match(text, i)
    if m:
        return m.end()
    if '0' <= c <= '9' or (c == '.' and i + 1 < n and '0' <= text[i + 1] <= '9'):
        end = i
        while end < n:
            m = _ppm_digits.match(text, end)
            if not m:
                break
            end = m.end()
            if end < n and text[end] in '+-' and text[end - 1] in 'eEpP':
                end += 1
            elif (end + 1 < n and text[end] == "'" and text[end + 1].isascii()
                  and (text[end + 1].isalnum() or text[end + 1] == '_')):
                end += 1
            else:
                break
        return end
    if i + 3 <= n and text[i:i+3] in _ppm_ops:
        return i + 3
    if i + 2 <= n and text[i:i+2] in _ppm_ops:
        return i + 2
    return i + 1


def _ppm_scan(text, line, limit=_ppm_token_limit, *, splices=()):
    if len(text) + len(splices) > _ppm_input_limit:
        raise _PPMError('macro input size limit exceeded', line)
    tokens = []
    i = cut = 0
    simple = None if splices else _ppm_simple
    while True:
        # Most tokens are a name or punctuator after plain spacing; anything else takes the general path below.
        if simple and (m := simple.match(text, i)):
            gap = m[1]
            line += gap.count('\n')
            if len(tokens) >= limit:
                raise _PPMError('macro token limit exceeded', line)
            tokens.append(_PPMToken(m[2], gap, line))
            i = m.end()
            continue
        start = i
        comments = False
        while i < len(text):
            ws = _ppm_space.match(text, i)
            if ws:
                i = ws.end()
            elif text.startswith('//', i):
                comments = True
                end = text.find('\n', i + 2)
                i = len(text) if end == -1 else end
            elif text.startswith('/*', i):
                comments = True
                end = text.find('*/', i + 2)
                if end < 0:
                    raise _PPMError('unterminated block comment', line + text.count('\n', start, i))
                i = end + 2
            else:
                break
        gap = text[start:i]
        lines = gap.count('\n')
        line += lines
        if comments:
            gap = '\n' * lines if lines else ' '
        if i == len(text):
            return tokens, gap
        # Cuts are zero-width: a token straddling one belongs to its first line.
        while cut < len(splices) and splices[cut] <= i:
            line += 1
            cut += 1
        if len(tokens) >= limit:
            raise _PPMError('macro token limit exceeded', line)
        end = _ppm_end(text, i, line)
        word = text[i:end]
        tokens.append(_PPMToken(word, gap, line))
        line += word.count('\n')
        i = end


# Literal conversion is *after* expansion: X(CAT(1,w)) can stringize 1w.
_ppm_number = re.compile(
    r"(?:(?:0[xX][0-9a-fA-F]+|0[bB][01]+|0[0-7]*|[1-9][0-9]*)"
    r"(?:[uU](?:[lL]{1,2})?|[lL]{1,2}[uU]?)?"
    r"|(?:[0-9]+\.[0-9]*|\.[0-9]+)(?:[eE][-+]?[0-9]+)?[fFlL]?"
    r"|[0-9]+[eE][-+]?[0-9]+[fFlL]?|[0-9]+[fF]"
    r"|0[xX](?:[a-fA-F0-9]+(?:\.[a-fA-F0-9]*)?|\.[a-fA-F0-9]+)[pP][-+]?[0-9]+[fFlL]?)"
    r"(?:_[a-zA-Z_0-9]+)?")


def _ppm_is_number(s):
    return '0' <= s[0] <= '9' or (s[0] == '.' and len(s) > 1 and '0' <= s[1] <= '9')


def _ppm_validate(t):
    s = t.text
    if _ppm_is_number(s):
        if "'" in s:
            digits = '0123456789abcdefABCDEF' if s.startswith(('0x', '0X')) else '0123456789'
            for i, c in enumerate(s):
                if c == "'" and (s[i-1] not in digits or i+1 == len(s) or s[i+1] not in digits):
                    raise _PPMError(f'invalid number: {s[:60]}', t.line)
            s = s.replace("'", '')
        if not _ppm_number.fullmatch(s):
            raise _PPMError(f'invalid number: {s[:60]}', t.line)
    elif len(s) == 1 and s not in '_(){}[];:,.?~+-*/%&|^!<>=#' and not (s.isascii() and s.isalpha()):
        raise _PPMError(f'invalid token: {s!r}', t.line)
    elif s in _ppm_variadic:
        raise _PPMError(f'{s} outside a variadic macro', t.line)


def _ppm_separator(left, right):
    # Never re-lex the whole prefix. Only the left token can grow at a join.
    first = right[0]
    if left == '/' and first in '/*':
        return True
    if len(left) <= 2 and (left + first in _ppm_ops or left + right[:2] in _ppm_ops):
        return True
    if _ppm_is_number(left):
        return first.isalnum() or first in "_.'" or (first in '+-' and left[-1] in 'eEpP')
    if left == '.' and first.isdigit():
        return True
    if left[-1].isalnum() or left[-1] == '_':
        return (first.isalnum() or first == '_' or
                # Wider than LITERAL_PREFIXES: an extra space never changes the tokens, so keep bfa4e30's spacing.
                (first in "\"'" and left in ('L', 'u', 'U', 'u8', *RAW_PREFIXES)))
    return left[-1] in "\"'" and first == '_'


def _ppm_render(tokens, tail, line, last, header):
    parts = []
    size = 0
    prev = ''
    dots = 0
    end = last - tail.count('\n')
    for t in tokens:
        if not header:
            _ppm_validate(t)
        gap = t.gap
        # Duplicated/reordered arguments must not shift later diagnostics.
        # A computed directive operand stays on one logical line.
        needed = gap.count('\n') if header else max(0, t.line - line)
        if gap.count('\n') != needed:
            if needed:
                gap = '\n' * needed + gap.rpartition('\n')[2]
            else:
                gap = ' '
        word = t.text
        breaks = word.count('\n')
        if breaks and (t.line < line or t.line + breaks > end):
            # A repeated raw literal has no second source span. Quote that copy
            # only here, after all stringizing has used its original spelling.
            head = word.index('R"')
            opening = word.index('(', head + 2)
            close = word.rindex('"')
            content = word[opening+1:close - (opening - head - 1)]
            word = word[:head] + json.dumps(content, ensure_ascii=False) + word[close+1:]
            breaks = 0
        if not gap and prev and (_ppm_separator(prev, word) or (dots == 2 and word[0] == '.')):
            gap = ' '
        dots = (1 if gap else dots + 1) if word == '.' else 0
        size += len(gap) + len(word)
        if size > _ppm_output_limit:
            raise _PPMError('macro output size limit exceeded', t.line)
        parts.extend((gap, word))
        line += needed + breaks
        prev = word
    missing = end - line
    if missing < 0:
        raise _PPMError('macro duplicates a multiline literal beyond its source lines', last)
    if size + missing + len(tail) > _ppm_output_limit:
        raise _PPMError('macro output size limit exceeded', last)
    parts.extend(('\n' * missing, tail))
    return ''.join(parts)


def _ppm_params(tokens):
    params = {}
    i = 2
    if i < len(tokens) and tokens[i].text == ')':
        return params, i + 1
    while i < len(tokens):
        word = tokens[i].text
        if word == '...':
            if i + 1 >= len(tokens) or tokens[i+1].text != ')':
                raise _PPMError('... must be the last macro parameter')
            params['__VA_ARGS__'] = len(params)
            return params, i + 2
        if not _ppm_id.fullmatch(word) or word in _ppm_variadic:
            raise _PPMError('expected macro parameter name or ...')
        if word in params:
            raise _PPMError(f'duplicate macro parameter {word[:60]!r}')
        params[word] = len(params)
        i += 1
        if i < len(tokens):
            if tokens[i].text == ')':
                return params, i + 1
            if tokens[i].text != ',':
                raise _PPMError('expected comma or ) in macro parameter list')
            i += 1
    raise _PPMError('unterminated macro parameter list')


class _PPMDefinition:
    def __init__(self, tokens):
        self.function = len(tokens) > 1 and tokens[1].text == '(' and not tokens[1].gap
        self.params, start = _ppm_params(tokens) if self.function else ({}, 1)
        self.variadic = '__VA_ARGS__' in self.params
        self.body = tokens[start:]
        self.body_size = sum(len(t.text) + len(t.gap) for t in self.body)
        self.options = {}
        self._check(0, len(self.body), False)
        self.signature = (self.function, len(self.params), self.variadic,
                          tuple((self.params.get(t.text, t.text), bool(i and t.gap))
                                for i, t in enumerate(self.body)))

    def _check(self, start, stop, optional):
        i = start
        while i < stop:
            word = self.body[i].text
            nxt = self.body[i+1].text if i + 1 < stop else None
            if word == '##' and (i == start or nxt in (None, '##')):
                raise _PPMError('## requires two operands')
            if word == '#' and self.function and nxt not in self.params and nxt != '__VA_OPT__':
                raise _PPMError('# must be followed by a macro parameter')
            if word in _ppm_variadic and not self.variadic:
                raise _PPMError(f'{word} requires a variadic macro')
            if word == '__VA_OPT__':
                if optional:
                    raise _PPMError('nested __VA_OPT__ is not allowed')
                if nxt != '(':
                    raise _PPMError('expected ( after __VA_OPT__')
                depth = 1
                for end in range(i + 2, stop):
                    s = self.body[end].text
                    depth += (s == '(') - (s == ')')
                    if not depth:
                        break
                else:
                    raise _PPMError('unterminated __VA_OPT__')
                self._check(i + 2, end, True)
                self.options[i] = end
                i = end
            i += 1


class _PPMExpansion:
    """One queue per argument prescan; replacement lists rejoin the same queue."""
    def __init__(self, macros, filename):
        self.macros = macros
        filename = str(filename)
        if len(filename) > _ppm_input_limit:
            raise _PPMError('macro filename size limit exceeded')
        self.filename = filename
        self.file = None
        self.counter = macros._counter
        self.work = self.start_work = min(macros._work, 3_000_000)
        self.chars = self.start_chars = min(macros._chars, 32 << 20)

    def _charge(self, line, work, chars=0):
        # Include discarded intermediate lists, repeated pastes and hideset copies.
        self.work -= work
        self.chars -= chars
        if self.work < 0 or self.chars < 0:
            raise _PPMError('macro expansion work limit exceeded', line)

    def _args(self, queue, call, macro):
        queue.popleft()  # (
        args = [[]]
        depth = 0
        while queue:
            t = queue.popleft()
            self._charge(call.line, 1)
            if t.text == '#' and '\n' in t.gap and queue and queue[0].text == 'include':
                raise _PPMError('#include inside macro arguments', t.line)
            if t.text == ')' and not depth:
                if not macro.params and args == [[]]:
                    args.clear()
                if macro.variadic and len(args) == len(macro.params) - 1:
                    args.append([])
                if len(args) != len(macro.params):
                    raise _PPMError(f'wrong argument count for macro {call.text[:60]!r}', call.line)
                return args, t
            if t.text == ',' and not depth and not (macro.variadic and len(args) == len(macro.params)):
                if len(args) >= len(macro.params):
                    raise _PPMError(f'too many arguments for macro {call.text[:60]!r}', call.line)
                args.append([])
            else:
                depth += (t.text == '(') - (t.text == ')')
                args[-1].append(t)
        raise _PPMError(f'unterminated call to macro {call.text[:60]!r}', call.line)

    def _stringize(self, tokens, line):
        parts = []
        for t in tokens:
            s = t.text
            self._charge(line, 1, 2 * len(s) + 1)
            if parts and t.gap:
                parts.append(' ')
            # Escape literal spellings, but a standalone backslash starts an escape.
            if '"' in s or ("'" in s and not _ppm_is_number(s)):
                s = s.replace('\\', '\\\\').replace('"', '\\"').replace('\n', '\\n')
            parts.append(s)
        quoted = '"' + ''.join(parts) + '"'
        if _ppm_end(quoted, 0, line) != len(quoted):
            raise _PPMError('invalid stringized macro argument', line)
        return quoted

    def _paste(self, left, right, line):
        if not right.text:
            return left
        if not left.text:
            return _PPMToken(right.text, left.gap, right.line, right.hide)
        self._charge(line, 1, len(left.text) + len(right.text))
        word = left.text + right.text
        if _ppm_end(word, 0, line) != len(word):
            raise _PPMError(f'## does not form a single token: {word[:60]!r}', line)
        return _PPMToken(word, left.gap, left.line, left.hide & right.hide)

    def _expanded(self, index, raw, cache, depth):
        if index not in cache:
            cache[index] = self.scan(raw[index], depth + 1)
        return cache[index]

    def _replace(self, macro, line, raw, cache, depth, start, stop):
        # Only ## in the definition is an operator. Empty operands are placemarkers
        # until the whole paste chain has been processed.
        body = macro.body
        result = []
        i = start
        while i < stop:
            self._charge(line, 1)
            paste = body[i].text == '##'
            if paste:
                i += 1
            gap = body[i].gap
            stringify = macro.function and body[i].text == '#'
            if stringify:
                i += 1
            word = body[i].text
            if word == '__VA_OPT__':
                end = macro.options[i]
                part = []
                if self._expanded(macro.params['__VA_ARGS__'], raw, cache, depth):
                    part = self._replace(macro, line, raw, cache, depth, i+2, end)
                i = end
            elif word in macro.params:
                index = macro.params[word]
                if stringify or paste or (i + 1 < stop and body[i+1].text == '##'):
                    part = raw[index]
                else:
                    part = self._expanded(index, raw, cache, depth)
            else:
                part = [_PPMToken(word, gap, line)]
            if stringify:
                part = [_PPMToken(self._stringize(part, line), gap, line)]
            self._charge(line, len(part))
            if part:
                t = part[0]
                first = _PPMToken(t.text, gap, t.line, t.hide)
            else:
                first = _PPMToken('', gap, line)
            if paste:
                result[-1] = self._paste(result[-1], first, line)
            else:
                result.append(first)
            if len(part) > 1:
                result.extend(part[1:])
            i += 1
        return [t for t in result if t.text]

    def scan(self, tokens, depth=0):
        if depth > 96:
            raise _PPMError('macro argument nesting limit exceeded', tokens[0].line if tokens else None)
        queue = deque(tokens)
        result = []
        carry = ''
        while queue:
            t = queue.popleft()
            word = t.text
            if carry:
                if not t.gap:
                    t = _PPMToken(word, carry, t.line, t.hide)
                carry = ''
            if word in self.macros._special:
                if word == '__COUNTER__':
                    value = str(self.counter)
                    self.counter += 1
                elif word == '__LINE__':
                    value = str(t.line)
                elif word == '__FILE__':
                    if self.file is None:
                        self.file = json.dumps(self.filename, ensure_ascii=False)
                    value = self.file
                else:
                    value = self.macros._special[word]
                self._charge(t.line, 1, len(value))
                result.append(_PPMToken(value, t.gap, t.line))
                continue
            macro = self.macros._defs.get(word)
            if (macro is None or word in t.hide or
                    (macro.function and (not queue or queue[0].text != '('))):
                result.append(t)
                continue
            raw, close = self._args(queue, t, macro) if macro.function else ([], t)
            # Only names hidden at both ends of a call are hidden throughout it.
            hide = (t.hide & close.hide) | {word}
            if len(hide) > 256:
                raise _PPMError('macro rescan depth limit exceeded', t.line)
            self._charge(t.line, 1, macro.body_size)
            replacement = self._replace(macro, t.line, raw, {}, depth, 0, len(macro.body))
            if not replacement:
                carry = t.gap
            for i in reversed(range(len(replacement))):
                item = replacement[i]
                gap = item.gap if i else t.gap
                self._charge(t.line, 1 + len(hide) + len(item.hide), len(item.text) + len(gap))
                hidden = item.hide | hide if item.hide else hide
                queue.appendleft(_PPMToken(item.text, gap, item.line, hidden))
        return result


class _PPMacros:
    """Per translation unit. The directive reader supplies logical lines and defaults."""
    def __init__(self):
        self._defs = {}
        self._counter = 0
        self._definition_budget = 24 << 20
        self._work = 24_000_000
        self._chars = 128 << 20
        now = time.localtime()
        month = 'Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split()[now.tm_mon - 1]
        self._special = dict.fromkeys(_ppm_builtins)
        self._special['__DATE__'] = f'"{month} {now.tm_mday:2} {now.tm_year:04}"'
        self._special['__TIME__'] = f'"{now.tm_hour:02}:{now.tm_min:02}:{now.tm_sec:02}"'

    def defined(self, name):
        return name in self._special or name in self._defs

    def undef(self, name):
        name = name.strip(' \t\v\f\r\n')
        if not _ppm_id.fullmatch(name) or name in _ppm_variadic:
            raise _PPMError('expected one macro name after #undef')
        self._special.pop(name, None)
        self._defs.pop(name, None)

    def define(self, text, *, line=1, splices=()):
        tokens, _ = _ppm_scan(text, line, 65_536, splices=splices)
        if not tokens or not _ppm_id.fullmatch(tokens[0].text) or tokens[0].text in _ppm_variadic:
            raise _PPMError('expected macro name after #define')
        if any('\n' in t.gap for t in tokens):
            raise _PPMError('expected one logical #define line')
        name = tokens[0].text
        macro = _PPMDefinition(tokens)
        old = self._defs.get(name)
        if name in self._special or (old is not None and old.signature != macro.signature):
            raise _PPMError(f'incompatible redefinition of macro {name[:60]!r}')
        if old is None:
            cost = 256 + 64 * len(tokens) + len(text)
            if cost > self._definition_budget:
                raise _PPMError('macro definition budget exceeded')
            self._definition_budget -= cost
            self._defs[name] = macro

    def split_prefixes(self, tokens):
        """Enma has no `u`/`U`/`u8` literal prefix, so with `#define u "pre"` the compiler expands `u"a"` to
        `"pre" "a"`. Split such a literal into the macro name and the plain literal."""
        out = []
        for t in tokens:
            prefix = _ppm_unsupported_prefix.match(t.text)
            macro = prefix and self._defs.get(prefix[1])
            if macro and not macro.function:
                out.extend((_PPMToken(prefix[1], t.gap, t.line), _PPMToken(t.text[prefix.end():], ' ', t.line)))
            else:
                out.append(t)
        return out

    def expand(self, text, filename, line, *, header=False, splices=()):
        """Splices are ordered offsets in the joined text, not token separators."""
        tokens, tail = _ppm_scan(text, line, splices=splices)
        if not self._defs.keys().isdisjoint(('u', 'U', 'u8')):
            tokens = self.split_prefixes(tokens)
        run = _PPMExpansion(self, filename)
        try:
            result = run.scan(tokens)
        except RecursionError:
            raise _PPMError('macro argument nesting limit exceeded', line) from None
        finally:
            self._work -= run.start_work - run.work
            self._chars -= run.start_chars - run.chars
        last = line + text.count('\n') + (0 if header else len(splices))
        expanded = _ppm_render(result, tail, line, last, header)
        self._counter = run.counter
        return expanded

# ---- conditional expressions ------------------------------------------------

# Conditional expressions and hosted standard-library limits.
def _pp_predefines() -> dict[str, str]:
    limits = {
        "__STDC_HOSTED__": "1", "CHAR_BIT": "8", "MB_LEN_MAX": "5",
        "CHAR_MIN": "(-128)", "CHAR_MAX": "127", "SCHAR_MIN": "(-128)", "SCHAR_MAX": "127",
        "UCHAR_MAX": "255", "SHRT_MIN": "(-32768)", "SHRT_MAX": "32767", "USHRT_MAX": "65535",
        "WCHAR_MIN": "0", "WCHAR_MAX": "65535", "BOOL_WIDTH": "1",
        "FLT_RADIX": "2", "FLT_ROUNDS": "1", "FLT_EVAL_METHOD": "0", "DECIMAL_DIG": "17",
    }
    for names, width in (("CHAR SCHAR UCHAR", 8), ("SHRT USHRT WCHAR", 16),
                         ("INT UINT LONG ULONG", 32), ("LLONG ULLONG PTRDIFF SIZE", 64)):
        for name in names.split():
            limits[name + "_WIDTH"] = str(width)
    # Writing the magnitude of the signed minimum directly would make it unsigned.
    for name, unsigned, width in (("INT", "UINT", 32), ("LONG", "ULONG", 32),
                                  ("LLONG", "ULLONG", 64), ("PTRDIFF", "SIZE", 64)):
        suffix = "LL" if width == 64 else ""
        high = str((1 << (width - 1)) - 1) + suffix
        limits[name + "_MIN"] = f"(-{high} - 1)"
        limits[name + "_MAX"] = high
        limits[unsigned + "_MAX"] = str((1 << width) - 1) + "U" + suffix
    suffixes = "DECIMAL_DIG DIG MANT_DIG MIN_EXP MIN_10_EXP MAX_EXP MAX_10_EXP HAS_SUBNORM MIN TRUE_MIN MAX EPSILON"
    single = "9 6 24 (-125) (-37) 128 38 1 0x1p-126f 0x1p-149f 0x1.fffffep+127f 0x1p-23f"
    double = "17 15 53 (-1021) (-307) 1024 308 1 0x1p-1022 0x1p-1074 0x1.fffffffffffffp+1023 0x1p-52"
    for prefix, values in (("FLT_", single), ("DBL_", double), ("LDBL_", double)):
        for suffix, value in zip(suffixes.split(), values.split(), strict=True):
            limits[prefix + suffix] = value
    return limits


_PPI_MAX_CHARS = 65536
_PPI_MAX_DEPTH = 2048
_PPI_MASK = (1 << 64) - 1
_PPI_TOKEN = re.compile(
    r'''[ \t\v\f\r\n]+|(?:u8|[uUL])?R"([^"\s()\\]{0,16})\(|L?"(?:[^"\\\r\n]|\\.)*"'''
    r"|L?'(?:[^'\\\r\n]|\\.)*'|[A-Za-z_][A-Za-z_0-9]*"
    r"|\.?[0-9](?:[eEpP][+-]|[A-Za-z0-9_'.])*"
    r"|&&|\|\||==|!=|<=|>=|<<|>>|\+\+|--|.", re.DOTALL)
_PPI_INTEGER = re.compile(
    r"(0[xX][0-9a-fA-F](?:'?[0-9a-fA-F])*|0[bB][01](?:'?[01])*|0(?:'?[0-7])*|[1-9](?:'?[0-9])*)"
    r"([uU](?:ll|LL|[lL])?|(?:ll|LL|[lL])[uU]?)?")
_PPI_ESCAPES = {"a": 7, "b": 8, "f": 12, "n": 10, "r": 13, "t": 9, "v": 11,
                "0": 0, "\\": 92, "'": 39, '"': 34, "?": 63}
_PPI_PRIORITY = {
    "(": 0, "?": 0, ":": 1, "||": 2, "&&": 3, "|": 4, "^": 5, "&": 6,
    "==": 7, "!=": 7, "<": 8, "<=": 8, ">": 8, ">=": 8, "<<": 9, ">>": 9,
    "+": 10, "-": 10, "*": 11, "/": 11, "%": 11,
}


def _ppi_tokens(text):
    end = 0
    while end < len(text):
        match = _PPI_TOKEN.match(text, end)
        token, end = match[0], match.end()
        if match[1] is not None:
            closing = ')' + match[1] + '"'
            stop = text.find(closing, end)
            if stop == -1:
                raise ValueError("unterminated raw string in #if")
            end = stop + len(closing)
            token = text[match.start():end]
        elif token in ("'", '"'):
            raise ValueError("unterminated character or string literal in #if")
        if token[0] not in " \t\v\f\r\n":
            yield match.start(), token


def _ppi_defined(text, macros):
    # Resolve only the operator, never its operand's expansion or text inside literals.
    if "defined" not in text:
        return text
    parts, start = [], 0
    tokens = _ppi_tokens(text)
    for pos, token in tokens:
        if token != "defined":
            continue
        parts.append(text[start:pos])
        at, name = next(tokens, (0, ""))
        parens = name == "("
        if parens:
            at, name = next(tokens, (0, ""))
        if not (name.isascii() and name.isidentifier()):
            raise ValueError("expected a macro name after defined in #if")
        start = at + len(name)
        if parens:
            at, close = next(tokens, (0, ""))
            if close != ")":
                raise ValueError("expected ')' after defined macro name in #if")
            start = at + 1
        parts.append(" 1 " if macros.defined(name) else " 0 ")
    parts.append(text[start:])
    return "".join(parts)


def _ppi_number(token):
    match = _PPI_INTEGER.fullmatch(token)
    if not match:
        if "." in token or re.search("[pP]" if token.lower().startswith("0x") else "[eE]", token):
            raise ValueError(f"floating-point literal not allowed in #if: {token[:40]!r}")
        raise ValueError(f"invalid integer literal in #if: {token[:40]!r}")
    digits = match[1].replace("'", "").lower()
    if digits.startswith(("0x", "0b")):
        base, digits = (16 if digits[1] == "x" else 2), digits[2:]
    else:
        base = 8 if digits.startswith("0") else 10
    digits = digits.lstrip("0") or "0"
    if len(digits) > 64 or (value := int(digits, base)) > _PPI_MASK:
        raise ValueError("integer literal exceeds 64 bits in #if")
    return value, value >= (1 << 63) or "u" in (match[2] or "").lower()


def _ppi_char(token):
    wide = token.startswith("L")
    body = token[2 if wide else 1:-1]
    if len(body) == 1 and (wide or body.isascii()):
        value = ord(body)
    elif len(body) == 2 and body[0] == "\\" and body[1] in _PPI_ESCAPES:
        value = _PPI_ESCAPES[body[1]]
    elif re.fullmatch(r"\\x[0-9a-fA-F]+", body):
        value = int(body[2:], 16)
    else:
        raise ValueError(f"invalid character constant in #if: {token[:40]!r}")
    if value > (65535 if wide else 255):
        raise ValueError("character constant out of range in #if")
    return value - 256 if not wide and value >= 128 else value, False


def _ppi_wrap(value, unsigned):
    value &= _PPI_MASK
    if not unsigned and value >= (1 << 63):
        value -= 1 << 64
    return value, unsigned


def _ppi_apply(op, left, right, live):
    b, ub = right
    # Untaken arms still contribute signedness to the result of '?:'.
    if op == ":":
        condition, (a, ua) = left
        return _ppi_wrap(a if condition else b, ua or ub)
    if left is None:
        if op == "!":
            return int(not b), False
        return _ppi_wrap(-b if op == "-" else ~b if op == "~" else b, ub)
    a, ua = left
    # Shifts keep the left operand's type; the count never promotes it.
    if op in ("<<", ">>"):
        if not live:
            return 0, ua
        if not 0 <= b <= 63:
            raise ValueError("shift count outside 0..63 in #if")
        return _ppi_wrap(a << b if op == "<<" else a >> b, ua)
    unsigned = ua or ub
    if not live:
        return 0, unsigned and op not in ("&&", "||", "==", "!=", "<", "<=", ">", ">=")
    if unsigned:
        a, b = a & _PPI_MASK, b & _PPI_MASK
    match op:
        case "&&": return int(bool(a and b)), False
        case "||": return int(bool(a or b)), False
        case "==": return int(a == b), False
        case "!=": return int(a != b), False
        case "<": return int(a < b), False
        case "<=": return int(a <= b), False
        case ">": return int(a > b), False
        case ">=": return int(a >= b), False
        case "+": value = a + b
        case "-": value = a - b
        case "*": value = a * b
        case "&": value = a & b
        case "|": value = a | b
        case "^": value = a ^ b
        case "/" | "%":
            if not b:
                raise ValueError("division by zero in #if" if op == "/" else "modulo by zero in #if")
            quotient = abs(a) // abs(b)
            if (a < 0) != (b < 0):
                quotient = -quotient
            value = quotient if op == "/" else a - quotient * b
        case _:
            raise ValueError(f"invalid #if operator: {op!r}")
    return _ppi_wrap(value, unsigned)


def _pp_condition(expr, macros, filename, line) -> bool:
    if len(expr) > _PPI_MAX_CHARS:
        raise ValueError(f"#if expression exceeds {_PPI_MAX_CHARS} characters")
    text = macros.expand(_ppi_defined(expr, macros), filename, line)
    if len(text) > _PPI_MAX_CHARS:
        raise ValueError(f"expanded #if expression exceeds {_PPI_MAX_CHARS} characters")
    # Each pending operator saves the active branch and its left operand.
    # Use an explicit stack: the #if nesting limit exceeds Python's recursion limit.
    pending, depth, live, current = [], 0, True, None
    tokens = _ppi_tokens(_ppi_defined(text, macros))
    while True:
        pos, token = next(tokens, (len(text), ""))
        if current is None:
            if not token:
                raise ValueError("expected operand at end of #if expression")
            if token in ("(", "+", "-", "!", "~"):
                pending.append((token, live, None))
                depth += 1
            elif token.startswith(("'", "L'")):
                current = _ppi_char(token)
            elif token[0] in "0123456789.":
                current = _ppi_number(token)
            elif token.isascii() and token.isidentifier():
                current = int(token == "true"), False
            else:
                raise ValueError(f"expected #if operand at column {pos + 1}, got {token[:40]!r}")
        else:
            if token == "(" or (token not in _PPI_PRIORITY and token not in ("", ")")):
                raise ValueError(f"unexpected token in #if at column {pos + 1}: {token[:40]!r}")
            # '?' associates to the right; ')' and ':' reduce to the nearest opener.
            priority = 2 if token == "?" else _PPI_PRIORITY.get(token, 1)
            while pending:
                op, outer, left = pending[-1]
                if op in ("(", "?") or (left is not None and _PPI_PRIORITY[op] < priority):
                    break
                pending.pop()
                if left is None or op == ":":
                    depth -= 1
                live = outer
                current = _ppi_apply(op, left, current, live)
            if not token:
                if pending:
                    raise ValueError("missing ')' in #if" if pending[-1][0] == "(" else "missing ':' in #if")
                return bool(current[0])
            if token == ")":
                if not pending or pending[-1][0] != "(":
                    raise ValueError("unexpected ')' in #if")
                pending.pop()
                depth -= 1
            elif token == ":":
                if not pending or pending[-1][0] != "?":
                    raise ValueError("unexpected ':' in #if")
                _, outer, condition = pending.pop()
                pending.append((":", outer, (condition[0], current)))
                live, current = outer and not condition[0], None
            else:
                pending.append((token, live, current))
                if token == "?":
                    depth += 1
                if token in ("?", "&&"):
                    live = live and bool(current[0])
                elif token == "||":
                    live = live and not current[0]
                current = None
        if depth > _PPI_MAX_DEPTH:
            raise ValueError(f"#if expression nesting exceeds {_PPI_MAX_DEPTH} levels")

# ---- source preprocessing ---------------------------------------------------

# The next include depends on all preceding expansions, not just on file text.
_pps_space = " \t\v\f"
_pps_id = re.compile(r"[a-zA-Z_][a-zA-Z_0-9]*")
_pps_event = re.compile(
    r'''//|/\*|(?<!\w)(?:u8|[LuU])?R"|["']|(?<!\w)[0-9][\w.]*(?:'[\w][\w.]*)*'''
    r'''|\b_Pragma\b|[<()#$`@\\]''')
_pps_raw = re.compile(r'([^\s()\\"]{0,16})\(')
_pps_pragma = re.compile(r'\s*\(\s*"((?:[^"\\\n]|\\.)*)"\s*\)', re.ASCII)
_pps_input_limit = 32 * 1024 * 1024
_pps_output_limit = 16 * 1024 * 1024
_pps_line_limit = 500000
_pps_include_limit = 16384


def _pps_splice(raw):
    """Keep the physical span for diagnostics; a splice adds no token separator."""
    start = at = 0
    cuts = []
    while at < len(raw):
        end = raw.find("\n", at)
        if end == -1:
            yield raw[start:].replace("\\\n", ""), cuts
            return
        splice = end > at and raw[end - 1] == "\\"
        if splice and end + 1 < len(raw):
            cuts.append(end - 1 - start - 2 * len(cuts))
        else:
            content = raw[start:end - 1] if splice else raw[start:end]
            yield content.replace("\\\n", ""), cuts
            cuts = []
            start = end + 1
        at = end + 1


def _pps_quote_end(text, match):
    token = match[0]
    at = match.end()
    if token.endswith('R"'):
        head = _pps_raw.match(text, at)
        if not head:
            raise ValueError("malformed raw string literal")
        close = ')' + head[1] + '"'
        end = text.find(close, head.end())
        if end < 0:
            return None, close
        return end + len(close), None
    while at < len(text) and text[at] != "\n":
        if text[at] == token:
            return at + 1, None
        at += 2 if text[at] == "\\" else 1
    what = "string" if token == '"' else "char"
    raise ValueError(f"unterminated {what} literal")


def _pps_lines(raw):
    """Mask comments before directive lookup. Defer ordinary quote errors in skipped groups."""
    block = close = issue = None
    parts, splices = [], []
    span = balance = size = 0

    def fragment(end):
        nonlocal cursor, size
        # Cuts inside a removed comment move to the next surviving fragment.
        while cursor < len(cuts) and cuts[cursor] <= end:
            splices.append(size + max(0, cuts[cursor] - left))
            cursor += 1
        parts.append(text[left:end])
        size += end - left

    for text, cuts in _pps_splice(raw):
        check_header = not span and "#" in text
        left = at = cursor = 0
        while at < len(text):
            if block is not None:
                end = text.find("*/", at)
                if end == -1:
                    left = len(text)
                    break
                block = None
                left = at = end + 2
                continue
            if close:
                end = text.find(close, at)
                if end == -1:
                    break
                at = end + len(close)
                close = None
                continue
            match = _pps_event.search(text, at)
            if not match:
                break
            token = match[0]
            at = match.end()
            if token == "<" and check_header:
                # In a direct <header> spelling, repeated slashes are not a comment.
                check_header = False
                prefix = "".join(parts) + text[left:match.start()]
                if re.fullmatch(r"\s*#\s*include\s*", prefix, re.ASCII):
                    end = text.find(">", at)
                    if end >= 0:
                        at = end + 1
            elif token in ("//", "/*"):
                fragment(match.start())
                parts.append(" ")
                size += 1
                if token == "//":
                    left = len(text)
                    break
                block = span + cursor
                left = at
            elif token.endswith(('"', "'")):
                try:
                    at, close = _pps_quote_end(text, match)
                except ValueError as error:
                    issue = span + bisect.bisect_right(cuts, match.start()), str(error)
                    break
                if close:
                    raw_start = span + bisect.bisect_right(cuts, match.start())
                    break
            elif token in ("(", ")"):
                balance += 1 if token == "(" else -1
        fragment(len(text))
        span += len(cuts) + 1
        if close:
            parts.append("\n")
            size += 1
            continue
        yield "".join(parts), span, balance, issue, block, splices
        parts.clear()
        splices = []
        span = balance = size = 0
        issue = None
        if block is not None:
            block = -1  # continues from the preceding logical line
    if close:
        yield "", span, balance, (raw_start, "unterminated raw string literal"), None, []


def _pps_identifier(text, directive):
    if not _pps_id.fullmatch(text):
        raise ValueError(f"#{directive} expects one macro name")
    return text


def _pps_seed(defines):
    macros = _PPMacros()
    try:
        for key, value in _pp_predefines().items():
            macros.define(f"{key} {value}")
        if isinstance(defines, str):
            defines = (defines,)
        size = 0
        for index, definition in enumerate(defines, 1):
            if not isinstance(definition, str) or any(c in definition for c in "\r\n\0"):
                raise ValueError("expected -DNAME[=VALUE]")
            size += len(definition.encode("utf-8"))
            if index > 4096 or size > 1048576:
                raise ValueError("command-line definition limit exceeded")
            key, sep, value = definition.partition("=")
            if not _pps_id.fullmatch(key):
                raise ValueError("expected -DNAME[=VALUE]")
            macros.define(key + " " + (value if sep else "1"))
    except (TypeError, ValueError, RecursionError) as error:
        raise LintInputError("<defines>:1", str(error)) from None
    return macros


def _pps_location(text, current):
    m = re.fullmatch(r'([0-9]+)(?:[ \t\v\f]+"([^"\r\n]+)")?', text)
    if m:
        digits = m[1].lstrip("0")
        if digits and len(digits) <= 10 and int(digits) <= 2147483647:
            name = m[2] or current
            if len(name) > 4096 or name.endswith("\\"):
                raise ValueError("unsupported #line filename")
            return name, int(digits)
    raise ValueError('expected #line N ["file"] with decimal N in 1..2147483647')


class _pps_if_macros:
    """Keep token origins when #if replaces defined(...) before macro expansion."""
    def __init__(self, macros, expr, splices):
        self.defined = macros.defined
        self.macros = macros
        self.expr = expr
        self.splices = splices

    def expand(self, text, filename, line):
        cuts = self.splices
        if text != self.expr:
            old = _ppi_tokens(self.expr)
            cuts = []
            try:
                for pos, _ in _ppi_tokens(text):
                    start, word = next(old)
                    while len(cuts) < len(self.splices) and self.splices[len(cuts)] <= start:
                        cuts.append(pos)
                    if word == 'defined' and next(old)[1] == '(':
                        next(old)
                        next(old)
            except StopIteration:
                raise ValueError('cannot map spliced #if tokens') from None
        return self.macros.expand(text, filename, line, splices=cuts)


def _pps_condition(stack, active, op, arg, macros, name, line, warn):
    if op in ("if", "ifdef", "ifndef"):
        if len(stack) >= 4096:
            raise ValueError("conditional nesting limit exceeded")
        if not active:
            take = False
        elif op == "if":
            take = _pp_condition(arg, macros, name, line)
        else:
            take = macros.defined(_pps_identifier(arg, op)) == (op == "ifdef")
        stack.append((active, take, False, name, line))
        return take
    if not stack:
        raise ValueError(f"unmatched #{op}")
    parent, taken, saw_else, origin, start = stack[-1]
    if parent and op in ("else", "endif") and arg:
        warn(name, line, f"extra tokens at end of #{op} directive")
    if op == "endif":
        stack.pop()
        return parent
    if saw_else:
        raise ValueError(f"#{op} after #else")
    take = parent and not taken and (op == "else" or _pp_condition(arg, macros, name, line))
    stack[-1] = (parent, taken or take, op == "else", origin, start)
    return take


@dataclass
class _pps_snapshot:
    name: str
    raw: str
    lines: int
    include_count: int = 0


class _pps_session:
    def __init__(self, root, macros, warnings):
        self.root = root
        self.macros = macros
        self.warnings = warnings
        self.files = {}
        self.once = set()
        self.output = []
        self.remaining = _pps_output_limit
        self.work = _pps_input_limit
        self.lines = _pps_line_limit
        self.includes = 0

    def emit(self, text):
        self.remaining -= len(text)
        if self.remaining < 0:
            raise ValueError("preprocessor output limit exceeded")
        self.output.append(text)

    def warn(self, name, line, message):
        if self.warnings is not None:
            if len(self.warnings) >= 4096:
                raise ValueError("preprocessor warning limit exceeded")
            self.warnings.append(f"{name}:{line}: {message}")

    def pragma(self, arg, key, name, line):
        if arg.strip(_pps_space) == "once":
            self.once.add(key)
        elif re.match(r"once\b", arg.lstrip(_pps_space)):
            _input_error(name, line, "malformed #pragma once")
        else:
            self.warn(name, line, "ignored unsupported #pragma " + arg)

    def code(self, text, splices, key, name, line, include_line=None):
        try:
            expanded = self.macros.expand(text, name, line, splices=splices)
        except (ValueError, RecursionError) as error:
            if include_line is not None and "unterminated call to macro" in str(error):
                _input_error(name, include_line, "#include inside macro arguments")
            _input_error(name, getattr(error, "line", None) or line, str(error))
        if len(expanded) > self.remaining:
            _input_error(name, line, "preprocessor output limit exceeded")
        # Only expanded code is checked: even a stray backslash may have been stringized.
        at = left = 0
        here = line
        while match := _pps_event.search(expanded, at):
            token = match[0]
            at = match.end()
            if token.endswith(('"', "'")):
                try:
                    at, close = _pps_quote_end(expanded, match)
                    if close:
                        raise ValueError("unterminated raw string literal")
                except ValueError as error:
                    _input_error(name, here + expanded.count("\n", left, match.start()), str(error))
            elif len(token) > 4096 and "'" in token:
                # The lint lexer looks back to the first digit at every separator.
                _input_error(name, here + expanded.count("\n", left, match.start()),
                             "digit-separated number exceeds token size limit")
            elif token == "_Pragma":
                here += expanded.count("\n", left, match.start())
                operand = _pps_pragma.match(expanded, at)
                if not operand:
                    _input_error(name, here, 'expected _Pragma("text")')
                self.pragma(re.sub(r'\\(["\\])', r'\1', operand[1]), key, name, here)
                self.emit(expanded[left:match.start()])
                breaks = operand[0].count("\n")
                self.emit(" " + "\n" * breaks)
                here += breaks
                left = at = operand.end()
            elif token in ("#", "$", "`", "@", "\\", "//", "/*"):
                _input_error(name, here + expanded.count("\n", left, match.start()),
                             f"unexpected token {token!r} after macro expansion")
        self.emit(expanded[left:])
        if not expanded.endswith("\n"):
            self.emit("\n")
        span = text.count("\n") + len(splices)
        delta = span - expanded.count("\n") - int(not expanded.endswith("\n"))
        if delta > 0:
            self.emit("\n" * delta)
        elif delta < 0:
            self.emit(_input_line(line + span, name))

    def include(self, arg, path, name, line, splices):
        if self.root is None:
            raise ValueError("standalone input contains a live #include directive")
        if not arg.startswith(('"', '<')):
            arg = self.macros.expand(arg, name, line, header=True, splices=splices).strip(_pps_space)
        header = re.match(r'"([^"\n]+)"|<([^>\n]+)>', arg)
        if not header:
            raise ValueError('expected #include "file" or <file> after macro expansion')
        if arg[header.end():].strip(_pps_space):
            self.warn(name, line, "extra tokens at end of #include directive")
        target = (header[1] or header[2]).replace("\\", "/")
        if target.startswith("/") or ":" in target or len(target) > 4096:
            raise ValueError("#include path must be relative and at most 4096 characters")
        self.includes += 1
        if self.includes > _pps_include_limit:
            raise ValueError("include count limit exceeded")
        parent = path if header[1] else self.root / "_"
        return _input_resolve(target, parent, self.root, name, line)

    def process(self, key, source, path, raw):
        """Suspend this file at each include. Macro state is shared, conditionals are not."""
        name, line = source, 1
        active = True
        stack = []
        pending, offsets = [], []
        start = depth = size = 0
        block_start = None
        try:
            for text, span, balance, issue, block, splices in _pps_lines(raw):
                if block is None:
                    block_start = None
                elif block >= 0:
                    block_start = name, line + block
                view = text.strip(_pps_space)
                if not view.startswith("#"):
                    if active:
                        if issue:
                            _input_error(name, line + issue[0], issue[1])
                        if not pending:
                            start = line
                        if splices:
                            offsets.extend(size + pos for pos in splices)
                        pending.append(text + "\n")
                        depth = max(0, depth + balance)
                        size += len(pending[-1])
                        # A function-like macro may take its '(' on the following line.
                        if size >= 16384 and not depth and view.endswith((";", "{", "}")):
                            self.code("".join(pending), offsets, key, name, start)
                            pending.clear()
                            offsets.clear()
                            size = 0
                    else:
                        self.emit("\n" * span)
                    line += span
                    continue
                body = view[1:].lstrip(_pps_space)
                head = _pps_id.match(body)
                op = head[0] if head else ""
                arg = body[len(op):].lstrip(_pps_space)
                lead = bisect.bisect_right(splices, len(text) - len(text.lstrip(_pps_space))) if splices else 0
                if pending:
                    include_line = line + lead if op == "include" else None
                    self.code("".join(pending), offsets, key, name, start, include_line)
                    pending.clear()
                    offsets.clear()
                    depth = size = 0
                if lead:
                    self.emit("\n" * lead)
                    line += lead
                    span -= lead
                    if issue:
                        issue = issue[0] - lead, issue[1]
                if splices:
                    skip = len(text.rstrip(_pps_space)) - len(arg)
                    splices = [max(0, pos - skip) for pos in splices[lead:]]
                if op in ("if", "ifdef", "ifndef", "elif", "else", "endif"):
                    macros = self.macros
                    if splices and op in ("if", "elif"):
                        macros = _pps_if_macros(macros, arg, splices)
                    active = _pps_condition(stack, active, op, arg, macros, name, line, self.warn)
                elif active and body:
                    if issue and op not in ("warning", "error", "include"):
                        _input_error(name, line + issue[0], issue[1])
                    if op == "define":
                        self.macros.define(arg, line=line, splices=splices)
                    elif op == "undef":
                        self.macros.undef(_pps_identifier(arg, op))
                    elif op == "include":
                        child = self.include(arg, path, name, line, splices)
                        yield child, name, line
                        line += span
                        self.emit(_input_line(line, name))
                        continue
                    elif op == "line":
                        payload = self.macros.expand(arg, name, line, header=True, splices=splices).strip(_pps_space)
                        name, line = _pps_location(payload, name)
                        self.emit(_input_line(line, name))
                        continue
                    elif op == "pragma":
                        self.pragma(arg, key, name, line)
                    elif op == "warning":
                        self.warn(name, line, "#warning " + arg)
                    elif op == "error":
                        raise ValueError("#error " + arg)
                    else:
                        raise ValueError(f"unknown preprocessor directive #{op or body[:32]}")
                self.emit("\n" * span)
                line += span
            if block_start:
                _input_error(*block_start, "unterminated block comment")
            if pending:
                self.code("".join(pending), offsets, key, name, start)
            if stack:
                _input_error(*stack[-1][-2:], "unterminated conditional; expected #endif")
        except LintInputError:
            raise
        except (ValueError, RecursionError, OSError) as error:
            _input_error(name, getattr(error, "line", None) or line, str(error))

    def run(self, path, name, text, what):
        frames = []
        active = {}

        def push(path, name, text, what, origin, line):
            key = _input_key(path) if path is not None else None
            if key not in self.files:
                if name is None:
                    name = _input_name(path, self.root)
                if not name or len(name) > 4096 or any(c in name for c in '\r\n"\0') or name.endswith("\\"):
                    raise ValueError("path cannot be represented in a #line directive")
                if text is None:
                    if path.is_file() and path.stat().st_size > _pps_input_limit:
                        raise ValueError(f"{what} exceeds input size limit")
                    try:
                        text = _input_read(path, what)
                    except LintInputError as error:
                        _input_error(name, 1, error.reason)
                self.files[key] = _pps_snapshot(name, text, text.count("\n") + 1)
            snap = self.files[key]
            if frames:
                snap.include_count += 1
            if key in self.once:
                return
            if active.get(key, 0) >= 2:
                _input_error(origin, line, f"include cycle: {snap.name!r} is already being included")
            if len(frames) >= 2048:
                _input_error(origin, line, "include depth limit exceeded")
            self.work -= len(snap.raw)
            self.lines -= snap.lines
            if self.work < 0 or self.lines < 0:
                _input_error(origin, line, "preprocessor input work limit exceeded")
            active[key] = active.get(key, 0) + 1
            frames.append((key, self.process(key, snap.name, path, snap.raw)))
            self.emit(_input_line(1, snap.name))

        origin, line = name, 1
        try:
            push(path, name, text, what, origin, line)
            while frames:
                key, frame = frames[-1]
                child = next(frame, None)
                if child is None:
                    frames.pop()
                    active[key] -= 1
                else:
                    target, origin, line = child
                    push(target, None, None, "included source", origin, line)
        except LintInputError:
            raise
        except (OSError, ValueError, RecursionError) as error:
            _input_error(origin, line, str(error))
        flags = tuple((snap.name, i == 0, key in self.once, snap.include_count)
                      for i, (key, snap) in enumerate(self.files.items()))
        return "".join(self.output), name, flags


def _pp_source(bundle=None, entry=None, root=None, text=None, defines=(), *, warnings=None, macros=None):
    """Return expanded source, entry name and include flags, even for a definitions-only unit."""
    if text is not None and bundle is not None:
        raise LintInputError("<input>", "text and bundle are mutually exclusive")
    if bundle is not None and entry is not None:
        raise LintInputError("<input>", "entry and bundle are mutually exclusive")
    macros = _pps_seed(defines) if macros is None else macros
    if text is not None:
        if not isinstance(text, str):
            raise LintInputError("<text>", "text must be a string")
        try:
            name = Path(entry).name if entry is not None else "<text>"
        except (OSError, TypeError, ValueError) as error:
            raise LintInputError(entry, f"invalid path: {error}") from None
        if len(text) > _pps_input_limit:
            _input_error(name, 1, "text input exceeds input size limit")
        try:
            text.encode("utf-8")
        except UnicodeEncodeError as error:
            _input_error(name, 1, f"text input is not valid UTF-8: {error.reason}")
        raw = _input_normalize(text.removeprefix("\ufeff"), f"{name}:1", "text input")
        return _pps_session(None, macros, warnings).run(None, name, raw, "text input")
    if bundle is not None:
        path = _input_path(bundle)
        return _pps_session(None, macros, warnings).run(path, path.name, None, "bundle")
    if entry is None:
        raise LintInputError("<input>", "entry, bundle or text is required")
    path = _input_path(entry)
    search = path.parent if root is None else _input_path(root)
    if not search.exists():
        raise LintInputError(search, "root does not exist")
    if not search.is_dir():
        raise LintInputError(search, "root is not a directory")
    return _pps_session(search, macros, warnings).run(path, _input_name(path, search), None, "entry")

# ---- portable input assembly ------------------------------------------------

# Portable input assembly for the standalone linter.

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


def build(bundle=None, entry=None, root=None, text=None, deep=False, defines=()):
    """Preprocess once for all checks; deep mode also exposes the expanded source."""
    warnings, macros = [], _pps_seed(defines)
    raw, name, flags = _pp_source(bundle, entry, root, text, defines, warnings=warnings, macros=macros)
    if text is not None:
        source = str(entry) if entry is not None else "<text>"
    else:
        source = str(_input_path(bundle if bundle is not None else entry))
    if text is not None or bundle is not None:
        # Unit already starts at (name, 1); only the standalone -E stream needs this frame.
        raw = raw.removeprefix(_input_line(1, name))
    unit = _input_unit(raw, name, source)
    state = {"entry": name, "source": source, "api": set(HOST_NAMES), "api_path": None,
             "bundle_errors": [], "include_snapshot": flags, "pp_warnings": warnings}
    if deep:
        state["expanded"] = raw
    state["known"] = declared_names(unit)
    state["file_scope"] = file_scope(unit)
    state["macros"] = frozenset(macros._defs)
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

# ---- semantic model and analysis --------------------------------------------

# ---- semantic analysis: local declarations, scopes and call graph ----

@dataclass(frozen=True)
class _DValue:
    kind: str = ''
    lvalue: bool = False
    const: bool = False
    decl_ref: str | None = ''  # Only bare-name decltype observes a binding's reference.


@dataclass(frozen=True)
class _DFunction:
    name: str
    params: tuple
    names: tuple
    result: str
    minimum: int
    variadic: bool = False
    templates: tuple = ()
    defaults: tuple = ()
    body: str = ''
    offset: int = 0


@dataclass(frozen=True, kw_only=True)
class _DSLambda(_DValue):
    # A local binding, not a type usable for conversions or a free overload.
    fn: _DFunction


@dataclass(frozen=True)
class _DMatch:
    fn: _DFunction
    params: tuple
    result: str
    bindings: tuple = ()


# Preserve diagnosed failures through the body cache without inventing a result type.
_DS_REJECTED = _DValue()
_DS_TYPE_SPACE = re.compile(r'\s*(::|[<>,*&])\s*')
_DS_STORAGE = re.compile(r'\b(?:extern|inline|static|consteval|constinit)\b')
_DS_ASSIGN = re.compile(r'(?<![!<>=])=(?!=|>)')
_DS_DECLARATOR_END = re.compile(r'[{(\[]')
_DS_CONSTEXPR = re.compile(r'\bconstexpr\b')
_DS_ALIASES = {'int': 'int32', 'float': 'float32', 'double': 'float64', 'wchar_t': 'wchar',
               'size_t': 'uint64', 'ptrdiff_t': 'int64', 'intptr_t': 'int64', 'uintptr_t': 'uint64',
               **{t + '_t': t for t in _calls_NUMERIC if 'int' in t}}
_DS_PRELUDE = _calls_NUMERIC | {'void', 'std::string', 'std::wstring', 'std::string_view', 'std::nullptr_t'}
_DS_GENERIC = frozenset('vector list deque map unordered_map set unordered_set pair optional stack queue'.split())
_DS_NAME = r'[A-Za-z_]\w*'
_DS_LAST = re.compile(r'\b(' + _DS_NAME + r')\s*$')
_DS_TYPE = re.compile(r'(const )?((?:std::)?\w+)(?:<(.*)>)?( const)?(\**)(&&?|)$')
_DS_UNSAFE_BODY = re.compile(r'\b(?:requires|if\s+!?\s*const(?:expr|eval)|class|struct|enum|union)\b|=>|\]\s*(?:\{|mutable\b)')
_DS_IF_CONSTEXPR = re.compile(r'if\s+constexpr\s*\(\s*(true|false)\s*\)')
# A discarded `if constexpr` arm outside a template is still rejected for member access on a non-class type.
_DS_SCALAR_MEMBER = re.compile(r'no member `\w+` on type `(?:' + '|'.join(sorted(_calls_NUMERIC)) + r')`')
_DS_REF_LAMBDA = re.compile(r'\[\s*&\s*\]\s*\(\s*\)\s*\{')
_DS_LAMBDA_EXPR = re.compile(r'\]\s*(?:\(|<\s*typename\b)')
_DS_LAMBDA = re.compile(r'\[\s*\]\s*(?P<types><\s*typename\s+\w+\s*>)?\s*\((?P<args>[^(){};=]+)\)\s*'
                        r'(?:->\s*(?P<result>[^{};()]+))?\{(?P<body>\s*return\b\s*(?P<root>\w+)'
                        r'(?:\s*(?:\.|->)\s*\w+|\s*\[\s*\d+\s*\])?\s*;\s*)\}')
_DS_CONTROL = re.compile(r'(if|while|for|switch|catch)\s*\(')
_DS_LABEL = re.compile(r'(?:case\s+(?:[+-]?\s*\d\w*|[\w:]+)|[A-Za-z_]\w*)\s*:(?!:)')
_DS_MEMBER = re.compile(r'\s*(\.|->)\s*(' + _DS_NAME + r')')
_DS_VECTOR = re.compile(r'std::vector<(' + _DS_NAME + r')>')
_DS_OPERATOR = re.compile(r'\boperator\s*([+*/%&|^-])\s*$')
_DS_BINARY = re.compile(r'(\w+(?:\.\d+)?)\s*([+*/%&|^-])\s*(\w+(?:\.\d+)?)')


def _ds_type(raw, aliases, known, depth=0):
    """Only promote a type to a positive fact if its entire spelling is understood."""
    if not raw or depth > 8 or len(raw) > 512:
        return ''
    text = _DS_TYPE_SPACE.sub(r'\1', ' '.join(raw.split()))
    m = _DS_TYPE.fullmatch(text)
    if not m:
        return ''
    before, name, inner, after, stars, ref = m.groups()
    if inner is not None:
        if name.removeprefix('std::') not in _DS_GENERIC or not name.startswith('std::'):
            return ''
        items = _deep_split(inner)
        if not items or len(items) != (2 if name in ('std::pair', 'std::map', 'std::unordered_map') else 1):
            return ''
        kinds = [_ds_type(item, aliases, known, depth + 1) for item in items]
        if not all(kinds):
            return ''
        name += '<' + ','.join(kinds) + '>'
    else:
        name = aliases.get(name, name if name in known or name == 'auto' else '')
        if not name:
            return ''
    if name.endswith('&'):
        if stars:
            return ''
        if ref and (ref == '&' or not name.endswith('&&')):
            name = name.rstrip('&') + '&'
        return name
    if (before or after) and name.endswith('*'):
        return ''  # top-level const on a pointer alias is not pointee const
    prefix = 'const ' if (before or after) and not name.startswith('const ') else ''
    result = prefix + name + stars + ref
    return result if len(result) <= 512 else ''


def _ds_value(kind, named=False):
    if not kind:
        return _DValue()
    lv = named or (kind.endswith('&') and not kind.endswith('&&'))
    ref = kind[len(kind.rstrip('&')):] if named else ''
    kind = kind.rstrip('&')
    const = kind.startswith('const ') and not kind.endswith('*')
    if const:
        kind = kind[6:]
    return _DValue(kind, lv, const and (lv or kind not in _calls_NUMERIC), ref)


def _ds_bad_return(dest, src, expr, functions):
    if dest in _calls_NUMERIC and dest != 'bool':
        return src.endswith('*') or src in ('std::string', 'std::wstring', 'std::string_view')
    if not dest.endswith('*') or src not in _dexpr_integers:
        return False
    # A resolved integer call isn't a null pointer constant. Don't guess the
    # value of identifiers, casts or arithmetic that might fold to zero.
    try:
        tokens, _, ends = _dexpr_tokens(expr)
    except _dexpr_skip:
        return False
    start, end = 0, len(tokens) - 2
    while start < end:
        if tokens[start] == '(' and ends[start] == end - 1:
            start += 1
            end -= 1
        elif tokens[start] in ('+', '-'):
            start += 1
        else:
            break
    if start + 1 == end:
        token = tokens[start].lower().replace("'", '')
        return bool(_dexpr_int.fullmatch(token) and not _dexpr_zero.fullmatch(token))
    if tokens[start] not in functions:
        return False
    opening = start + 1
    if tokens[opening] == '<':
        opening = next((i for i in range(opening + 1, end) if tokens[i] == '('), end)
    return tokens[opening] == '(' and ends.get(opening) == end - 1


def _ds_decl(text, aliases, known, unnamed=False):
    text = _DS_STORAGE.sub('', text).strip()
    if unnamed and (kind := _ds_type(text, aliases, known)):
        return kind, ''
    name = _DS_LAST.search(text)
    if not name or not name.start() or text[:name.start()].rstrip().endswith('::'):
        return '', ''
    kind = _ds_type(text[:name.start()], aliases, known)
    return kind, name[1]


def _ds_opaque_name(text):
    # A declarator can hide a known receiver even when we cannot verify its type.
    if m := re.match(r'(?:\w+\s+)*decltype\s*\(', text):
        close = matching_bracket(text, m.end() - 1, '(', ')')
        text = 'decltype ' + text[close + 1:]
    head = re.split(r'[=({\[]', text, maxsplit=1)[0]
    head = re.sub(r'\b(?:static|extern|constexpr|const|volatile)\b', ' ', head).strip()
    m = re.fullmatch(r'[\w:]+(?:\s*<[^;()]*>[\s*&]*|[\s*&]+)(' + _DS_NAME + r')', head)
    return m[1] if m else ''


def _ds_alias(text, aliases, known):
    m = _calls_USING_ALIAS.fullmatch(text)
    if m:
        aliases[m[1]] = _ds_type(m[2], aliases, known)
        return True
    if text.startswith('typedef '):
        kind, name = _ds_decl(text[8:], aliases, known)
        if name:
            aliases[name] = kind
        return True
    return False


def _ds_fields(body, aliases, known):
    # An unparsed declaration could be the very member we are about to reject.
    fields = {}
    if re.search(r'\b(?:operator|friend|property|static|mutable)\b|[(){}\[\]]', body):
        return None
    for statement in body.split(';'):
        statement = re.sub(r'^\s*(?:public|protected|private)\s*:', '', statement).strip()
        if not statement:
            continue
        parts = _deep_split(statement)
        if not parts:
            return None
        kind, name = _ds_decl(parts[0].partition('=')[0], aliases, known)
        if not name or not kind or 'auto' == kind:
            return None
        fields[name] = kind
        for part in parts[1:]:
            name = part.partition('=')[0].strip()
            if kind.endswith(('*', '&')) or not IDENT.fullmatch(name):
                return None
            fields[name] = kind
    return fields


def _ds_signature(head, args, aliases, known, body, offset):
    templates, defaults = [], []
    prefix = re.match(r'template\s*<', head)
    if prefix:
        stop = matching_bracket(head, prefix.end() - 1, '<', '>')
        items = _deep_split(head[prefix.end():stop])
        if not items or len(items) > 32:
            return None
        aliases = aliases.copy()
        for item in items:
            param, sep, default = item.partition('=')
            m = re.fullmatch(r'(?:class|typename)\s+(' + _DS_NAME + r')', param.strip())
            if not m or m[1] in templates:
                return None
            default = _ds_type(default, aliases, known) if sep else ''
            if sep and not default:
                return None
            templates.append(m[1])
            defaults.append(default)
            aliases[m[1]] = m[1]
        head = head[stop + 1:].lstrip()
    operator = _DS_OPERATOR.search(head)
    if operator:
        head = head[:operator.start(1)]
    result, name = _ds_decl(re.sub(r'\bconstexpr\b', '', head), aliases, known)
    if not result or not name:
        return None
    if operator:
        name += operator[1]
    parts = _deep_split(args) if args.strip() not in ('', 'void') else ()
    if parts is None or len(parts) > 128:
        return None
    variadic = bool(parts and parts[-1] == '...')
    params, names, minimum = [], [], 0
    for item in (parts[:-1] if variadic else parts):
        declaration, sep, _ = item.partition('=')
        out = re.match(r'out\s+', declaration.strip())
        if out:
            declaration = declaration.strip()[out.end():]
        kind, param = _ds_decl(declaration, aliases, known, True)
        if not kind or kind == 'void':
            return None
        if re.search(r'\bauto\b', kind):
            invented = f'__auto_{len(params)}'
            if invented in templates:
                return None
            templates.append(invented)
            defaults.append('')
            kind = re.sub(r'\bauto\b', invented, kind)
        if not sep:
            minimum = len(params) + 1
        names.append(param)
        params.append(kind + ('&' if out and not kind.endswith('&') else ''))
    return _DFunction(name, tuple(params), tuple(names), result, minimum, variadic,
                      tuple(templates), tuple(defaults), body, offset)


def _ds_identity(fn):
    positions = {name: f'@{i}' for i, name in enumerate(fn.templates)}
    types = tuple(IDENT.sub(lambda m: positions.get(m[0], m[0]),
                            p if p.endswith(('*', '&')) else p.removeprefix('const ')) for p in fn.params)
    return types, fn.variadic, len(fn.templates)


class _DScope(dict):
    """A body's names over the shared globals, which stay fixed while a body is walked. Copying a scope at every block
    copies only the locals: a full copy of thousands of globals made the deep walk grow faster than the unit."""
    __slots__ = ('outer',)

    def __init__(self, outer):
        self.outer = outer

    def __missing__(self, name):
        return self.outer[name]

    def __contains__(self, name):
        return dict.__contains__(self, name) or name in self.outer

    def get(self, name, default=None):
        return dict.get(self, name, default) if dict.__contains__(self, name) else self.outer.get(name, default)

    def copy(self):
        scope = _DScope(self.outer)
        dict.update(scope, self)
        return scope


class _DKnown:
    """Known types plus a scope's aliases, for the expression parser's membership tests: building their union for
    every expression cost more than the tests."""
    __slots__ = ('known', 'aliases')

    def __init__(self, known, aliases):
        self.known, self.aliases = known, aliases

    def __contains__(self, name):
        return name in self.known or name in self.aliases


class _DSemantics:
    def __init__(self, unit, state):
        self.unit = unit
        self.text = unit.text
        self.raw = unit.source_text
        self.known = set(_DS_PRELUDE)
        self.aliases = dict(_DS_ALIASES)
        self.structs, self.functions, self.starts = {}, {}, {}
        self.globals, self.initializers, self.constants = {}, [], {}
        self.specializations, self.operators = {}, set()
        self.binary, self.open_operators = set(), False
        self.in_template = False
        self.discarded = 0
        self.api = set(state.get('api') or ()) | api_bare_names(unit)
        self.api_ranges, self.blocked, self.invalid = {}, set(), set()
        self.declared = state.get('known', ())
        self.bare = {}
        self.closed = (bool(state.get('api')) and not state.get('bundle_errors') and len(unit.files) == 1 and
                       not re.search(r'\b(?:import|namespace|using|enum)\b|#(?!line\b)', self.text))
        self.calls, self.results, self.active = {}, {}, set()
        self.findings, self.skipped = {}, set()
        self.report = dict(inferred=0, instantiated=0, resolved=0, unresolved=0, reasons=[])
        self.work = 200000
        self.body_budget = 4000000

    def skip(self, pos, reason):
        if pos not in self.skipped:
            self.skipped.add(pos)
            self.report['unresolved'] += 1
        reasons = self.report['reasons']
        if len(reasons) < 12 and reason not in reasons:
            reasons.append(reason)
        return _DValue()

    def emit(self, pos, rule, message):
        if self.discarded and not (rule == 'inference' and _DS_SCALAR_MEMBER.fullmatch(message)
                                   and self.scalar_variable(pos)):
            return
        if self.in_template and rule == 'inference':
            rule = 'template'
        file, line = self.unit.at(self.unit.line_of(pos))
        key = file, line, rule, message
        self.findings[key] = Finding(rule, file, line, message)

    def index(self):
        operator_count = 0
        for pos, statement in self.unit.statements():
            head = statement.strip()
            if not head:
                continue
            pos += len(statement) - len(statement.lstrip())
            if word_here(head, 0, 'static_assert'):
                self.initializers.append((pos, pos + len(head)))
                continue
            if _ds_alias(head, self.aliases, self.known):
                continue
            if m := TYPE_BODY.match(head):
                if ':' not in head[:m.end()] and head.endswith('}'):
                    fields = _ds_fields(head[m.end():-1], self.aliases, self.known | {m[1]})
                    if fields is not None:
                        self.structs[m[1]] = fields
                        self.known.add(m[1])
                continue
            if re.match(r'(?:inline\s+)?namespace\b', head):
                self.blocked.update(_calls_namespace_functions(head))
                if re.search(r'\boperator\b', head):
                    self.operators.add('*')
                self.skip(pos, 'namespace scope')
                continue
            if re.match(r'using\b', head):
                self.skip(pos, 'using directive')
                if '::' in head:
                    self.blocked.add(head.rsplit('::', 1)[-1].strip())
                continue
            prefix = re.match(r'template\s*<', head)
            start = matching_bracket(head, prefix.end() - 1, '<', '>') + 1 if prefix else 0
            opening = head.find('(', start)
            if prefix and re.match(r'\s*requires\b', head[start:]):
                self.blocked.update(CALL_HEAD.findall(head[start:].split('{', 1)[0]))
                self.skip(pos, 'constrained overload')
                continue
            if opening < 0 or ('=' in head[start:opening] and 'operator' not in head[start:opening]):
                if prefix:
                    self.skip(pos, 'non-function template')
                elif not TYPE_DECL.match(head):
                    self.initializers.append((pos, pos + len(head)))
                continue
            operator = _DS_OPERATOR.search(head[:opening])
            if not operator and re.search(r'\boperator\b', head[:opening]):
                self.skip(pos, 'unsupported user operator')
                continue
            specialization = re.fullmatch(r'template\s*<\s*>\s*(.+?\b(\w+))\s*<(.+)>\s*', head[:opening], re.S)
            if specialization:
                stop = matching_bracket(head, opening, '(', ')')
                tail = skip_space(head, stop + 1, len(head))
                fn = _ds_signature(specialization[1], head[opening + 1:stop], self.aliases,
                                   self.known, self.raw[pos + tail + 1:pos + len(head) - 1], pos + specialization.start(2))
                items = _deep_split(specialization[3])
                types = tuple(_ds_type(t, self.aliases, self.known) for t in items or ())
                if fn and types and all(types) and head[tail:tail + 1] == '{' and head.endswith('}'):
                    self.specializations[fn.name, types] = fn
                    self.starts[fn.offset] = pos + tail + 1
                else:
                    self.blocked.add(specialization[2])
                    self.skip(pos, 'unsupported specialization')
                continue
            name = operator or _DS_LAST.search(head[:opening])
            if not name or not name.start():
                if prefix or head.endswith('}'):
                    self.skip(pos, 'unsupported declarator')
                    if m := re.search(r'\b(\w+)\s*<[^()]*>\s*\(', head[start:]):
                        self.blocked.add(m[1])
                else:
                    self.initializers.append((pos, pos + len(head)))
                continue
            closing = matching_bracket(head, opening, '(', ')')
            tail = skip_space(head, closing + 1, len(head))
            if word_here(head, tail, 'noexcept'):
                tail = skip_space(head, tail + 8, len(head))
            defined = head[tail:tail + 1] == '{' and head.endswith('}')
            fn = None
            if defined or tail == len(head):
                body = self.raw[pos + tail + 1:pos + len(head) - 1] if defined else ''
                fn = _ds_signature(head[:opening], head[opening + 1:closing], self.aliases,
                                   self.known, body, pos + name.start())
            if operator:
                if not fn or len(fn.params) != 2 or fn.minimum != 2 or fn.variadic:
                    self.skip(pos, 'unsupported binary operator')
                    continue
                self.binary.add(operator[1])
                operator_count += 1
                if fn.templates:
                    self.operators.add('*')
                else:
                    self.operators.update(_ds_value(t).kind for t in fn.params)
            if fn is None:
                self.blocked.add(name[1])
                self.skip(pos, 'unsupported function signature')
                continue
            if defined:
                self.starts[fn.offset] = pos + tail + 1
            group = self.functions.setdefault(fn.name, {})
            group.setdefault(_ds_identity(fn), []).append(fn)
        # A hidden friend, member, import or unsupported overload makes the free set incomplete.
        self.open_operators = (operator_count != len(re.findall(r'\boperator\b', self.text)) or
                               bool(re.search(r'\b(?:import|using\s+namespace)\b', self.text)))
        self.validation_types = {} if self.open_operators or '*' in self.operators else {
            k: fields for k, fields in self.structs.items() if k not in self.operators}
        self.blocked.update(self.known)
        self.canonical = self.known.copy()
        self.known.update(k for k, v in self.aliases.items() if v)
        # Bare library names can coexist with local overloads of a different arity.
        collisions = self.api.intersection(self.functions)
        if collisions:
            catalog = _api_load_arities()
            namespaces, named = _api_global_imports(self.unit, catalog)
            for name in collisions:
                resolved = _api_resolve(name, name, catalog, namespaces, named, ())
                if resolved:
                    self.api_ranges[name] = resolved[1]
                else:
                    self.blocked.add(name)
        for groups in self.functions.values():
            for group in groups.values():
                if len(group) > 1:
                    self.redeclarations(group)

    def redeclarations(self, group):
        first = group[0]
        defined = first.offset in self.starts
        for fn in group[1:]:
            if fn.templates:
                if fn.minimum < first.minimum:
                    self.emit(fn.offset, 'template', f'default argument for `{fn.name}` added after its first declaration')
                    self.invalid.add(fn.name)
                    return
            elif fn.offset in self.starts:
                if defined:
                    self.emit(fn.offset, 'overload', f'duplicate definition of `{fn.name}` with the same parameter types')
                    return
                defined = True

    def candidates(self, name, pos):
        # Prefer declarations visible here. A call without a viable arity gets a second lookup below.
        groups = self.functions[name].values()
        earlier = any(group[0].offset <= pos for group in groups)
        for group in groups:
            visible = [fn for fn in group if not earlier or fn.offset <= pos]
            if not visible:
                continue
            fn = next((item for item in group if item.offset in self.starts), visible[0])
            minimum = min(item.minimum for item in visible)
            defaults = visible[0].defaults
            if fn.minimum != minimum or fn.defaults != defaults:
                fn = _DFunction(fn.name, fn.params, fn.names, fn.result, minimum, fn.variadic,
                                fn.templates, defaults, fn.body, fn.offset)
            yield fn

    def impossible(self, match, args):
        # Ranking has no class graph; here we know exactly which aggregates have no user conversions.
        for arg, param in zip(args, match.params):
            lhs, rhs = _ds_value(param).kind, arg.kind
            if lhs == rhs:
                continue
            if lhs in self.structs or rhs in self.structs:
                if '<' not in lhs and '<' not in rhs:
                    return True
            if lhs in ('std::string', 'std::string_view', 'std::wstring') and rhs in _calls_NUMERIC:
                # A literal zero could also initialize a character pointer.
                if arg.lvalue or rhs not in ('int32', 'uint32', 'int64', 'uint64'):
                    return True
        return False

    def resolve(self, pos, name, args, explicit, only_templates=False):
        if name in self.invalid:
            return _DS_REJECTED  # the redeclaration itself was diagnosed
        if (name not in self.functions or name in self.blocked or
                any(_api_range_intersects(len(args), len(args), lo, hi) for lo, hi in self.api_ranges.get(name, ()))):
            return self.skip(pos, 'external or incomplete overload set')
        if len(args) > 128 or len(explicit) > 32 or len(self.functions[name]) > 64 or self.work <= 0:
            return self.skip(pos, 'call budget')
        if not all(explicit) or any(not a.kind or a.kind == 'void' for a in args):
            return self.skip(pos, 'unknown argument')
        group = tuple(fn for fn in self.candidates(name, pos) if fn.templates or not (explicit or only_templates))
        if not group:
            return self.skip(pos, 'no visible template')
        if not (explicit or only_templates) and not any(
                fn.minimum <= len(args) and (fn.variadic or len(args) <= len(fn.params)) for fn in group):
            # A later ordinary overload or merged parameter default can supply the missing arity.
            later = tuple(fn for fn in self.candidates(name, len(self.text)) if not fn.templates)
            group = tuple(fn for fn in group if fn.templates) + later
        return self.select(pos, name, args, explicit, group)

    def select(self, pos, name, args, explicit, group, local=False):
        key = group, args, explicit
        if key not in self.calls:
            self.work -= 1 + len(group) * max(1, len(args))
            matches, reason = [], ''
            for fn in group:
                if len(args) < fn.minimum or (not fn.variadic and len(args) > len(fn.params)):
                    continue
                if not fn.templates:
                    matches.append(_DMatch(fn, fn.params, fn.result))
                    continue
                status, match, why = _deep_instantiate(fn, args, explicit)
                if status == 'unknown':
                    return self.skip(pos, 'unsupported deduction')
                if status == 'ok':
                    matches.append(match)
                elif not reason:
                    reason = why
            matches = tuple(m for m in matches if not self.impossible(m, args))
            status, match = _deep_rank(matches, args) if matches else ('no-match', None)
            self.calls[key] = status, match, reason if not matches else ''
            if status == 'ok':
                self.report['resolved'] += 1
        status, match, reason = self.calls[key]
        if status == 'unknown':
            return self.skip(pos, 'uncertain conversions or ranking')
        if status != 'ok':
            if not local and status == 'no-match' and any(
                    fn.offset > pos and fn.minimum <= len(args) and (fn.variadic or len(args) <= len(fn.params))
                    for group in self.functions[name].values() for fn in group):
                return self.skip(pos, 'possible later overload')
            types = ', '.join(a.kind for a in args)
            if status == 'ambiguous':
                self.emit(pos, 'overload', f'ambiguous call to `{name}({types})`: equally ranked candidates')
            elif all(fn.templates for fn in group):
                detail = ': ' + reason if reason else ''
                self.emit(pos, 'template', f'no matching function template for `{name}({types})`{detail}')
            else:
                self.emit(pos, 'overload', f'no matching overload for `{name}({types})`')
            return _DS_REJECTED
        specialization = None if local else self.specializations.get((name, tuple(t for _, t in match.bindings)))
        if specialization:
            if specialization.params != match.params or specialization.result != match.result:
                return self.skip(pos, 'specialization mismatch')
            return self.body(_DMatch(specialization, specialization.params, specialization.result), pos)
        if not match.fn.templates and 'auto' not in match.result:
            return _ds_value(match.result)
        return self.body(match, pos)

    def member(self, pos, value, op, field):
        kind = value.kind
        if not kind:
            return value
        if op == '->' and kind.endswith('*'):
            value = _ds_value(kind[:-1], True)
            kind = value.kind
        elif kind.endswith('*') or op == '->':
            if kind.endswith('*') or kind in self.structs or kind in _calls_NUMERIC:
                self.emit(pos, 'inference', f'cannot use `{op}{field}` on `{kind}`')
                return _DValue()
            return self.skip(pos, 'unsupported member operator')
        if kind in self.structs and field in self.structs[kind]:
            typ = self.structs[kind][field]
            result = _ds_value(typ, value.lvalue)
            if value.const and not typ.endswith('&'):
                return _DValue(result.kind, result.lvalue, True)
            return result
        if kind in self.structs or kind in _calls_NUMERIC or kind == 'std::nullptr_t':
            self.emit(pos, 'inference', f'no member `{field}` on type `{kind}`')
            return _DValue()
        return self.skip(pos, 'unmodelled member')

    def expr_scope(self, source, env, aliases):
        # Only source tokens see a shadowing alias. Already bound kinds (including
        # vector elements) must keep their identity through inference and decltype.
        shadowed = self.canonical.intersection(aliases)
        if not shadowed:
            return source, aliases
        scope = aliases.copy()
        for name in shadowed:
            del scope[name]
        try:
            tokens, starts, _ = _dexpr_tokens(source)
        except _dexpr_skip:
            return '', scope
        keys, parts, last = {}, [], 0
        for i, at in enumerate(starts):
            name = tokens[i]
            if name not in shadowed or name in env or (i and tokens[i - 1] in ('.', '->', '::')):
                continue
            if name not in keys:
                key = f'__deep_type_{i}'
                while key in env or key in scope or key in self.known or key in source:
                    key += '_'
                keys[name] = key
                scope[key] = aliases[name]
            parts.extend((source[last:at], keys[name]))
            last = at + len(name)
        parts.append(source[last:])
        return ''.join(parts), scope

    def expr(self, start, end, env, aliases, depth=0):
        """Reduce local calls and field reads in place of primary expressions, never their surrounding operators."""
        text = self.text
        start = skip_space(text, start, end)
        if depth > 16 or end - start > 8192 or self.work <= 0:
            return self.skip(start, 'expression budget')
        self.work -= 1
        if start >= end:
            return _DValue()
        if (_DS_UNSAFE_BODY.search(text, start, end) or _DS_LAMBDA_EXPR.search(text, start, end)
                or '#' in text[start:end]):
            return self.skip(start, 'unsupported expression')
        expr_env = env
        fragments, last, at = [], start, start
        while m := IDENT.search(text, at, end):
            name, at = m[0], m.end()
            if m.start() > start and (text[m.start() - 1].isalnum() or text[m.start() - 1] == '_'):
                continue
            if not own_name(text, m.start(), at):
                continue
            pos = skip_space(text, at, end)
            value = env.get(name)
            local = isinstance(value, _DSLambda)
            if local or (name in self.functions and value is None):
                if local and (pos >= end or text[pos] != '('):
                    return self.skip(m.start(), 'indirect lambda use')
                explicit = ()
                template_id = pos < end and text[pos] == '<'
                if template_id:
                    stop = _api_angle_end(text[start:end], pos - start)
                    if stop is None:
                        return self.skip(m.start(), 'unsupported template-id')
                    stop += start
                    inner = text[pos + 1:stop]
                    items = _deep_split(inner) if inner.strip() else ()
                    if items is None:
                        return self.skip(m.start(), 'unsupported template arguments')
                    explicit = tuple(_ds_type(item, aliases, self.known) for item in items)
                    pos = skip_space(text, stop + 1, end)
                if pos >= end or text[pos] != '(':
                    return self.skip(m.start(), 'function as value')
                stop = matching_bracket(text, pos, '(', ')', end)
                if stop == end:
                    return self.skip(m.start(), 'incomplete call')
                raw = self.raw[pos + 1:stop]
                items = _deep_split(raw) if raw.strip() else ()
                if items is None or len(items) > 128:
                    return self.skip(m.start(), 'unsupported argument list')
                args, cursor = [], pos + 1
                for item in items:
                    where = self.raw.find(item, cursor, stop)
                    if where < 0:
                        return self.skip(m.start(), 'unmapped argument')
                    cursor = where + len(item)
                    args.append(self.expr(where, cursor, env, aliases, depth + 1))
                if local:
                    if self.work <= 0 or any(not a.kind or a.kind == 'void' for a in args):
                        return self.skip(m.start(), 'unknown lambda argument')
                    value = self.select(m.start(), name, tuple(args), (), (value.fn,), local=True)
                else:
                    value = self.resolve(m.start(), name, tuple(args), explicit, template_id)
                at = stop + 1
            elif value is None:
                continue
            while True:
                member = _DS_MEMBER.match(text, at, end)
                if not member:
                    # Only bridge a subscript when the next field needs our local struct table.
                    opening = skip_space(text, at, end)
                    if (opening == end or text[opening] != '[' or not (vector := _DS_VECTOR.fullmatch(value.kind))
                            or vector[1] not in self.structs):
                        break
                    stop = matching_bracket(text, opening, '[', ']', end)
                    self.work -= 1 + (stop - opening) // 128
                    if self.work <= 0:
                        return self.skip(opening, 'expression budget')
                    if stop == end or not (member := _DS_MEMBER.match(text, stop + 1, end)):
                        break
                    index = self.expr(opening + 1, stop, env, aliases, depth + 1)
                    value = _dexpr_member(value, '[]', (index,))
                    if not value.kind:
                        value = self.skip(opening, 'unknown vector index')
                if value.kind.startswith('std::') and value.kind != 'std::nullptr_t':
                    break  # the expression parser knows prelude methods and subscripts
                if (member[2] in ('operator', 'template', 'to_bytes', 'from_bytes') or member[2].startswith('__')
                        or text.startswith('::', skip_space(text, member.end(), end), end)):
                    return self.skip(m.start(), 'special member')
                if member[1] == '.' and text[member.start(1) - 1:member.start(1)] == '.':
                    break
                value = self.member(member.start(2), value, member[1], member[2])
                at = member.end()
            if at == m.end():
                continue
            if expr_env is env:
                expr_env = env.copy()
            key = f'__deep_{m.start()}'
            while key in expr_env or key in text[start:end]:
                key += '_'
            expr_env[key] = value
            fragments.extend((self.raw[last:m.start()], key))
            last = at
        fragments.append(self.raw[last:end])
        rendered = ''.join(fragments).strip()
        if rendered in expr_env:
            value = expr_env[rendered]
            return _DValue(value.kind, value.lvalue, value.const) if value.decl_ref else value

        rendered, aliases = self.expr_scope(rendered, expr_env, aliases)
        external = False

        def resolve(name, args, explicit=()):
            nonlocal external
            if name in env or name not in self.functions:
                external = True
                return _DValue()
            kinds = tuple(_ds_type(t, aliases, self.known) for t in explicit)
            return self.resolve(start, name, tuple(args), kinds)

        known = self.known if aliases is self.aliases else _DKnown(self.known, aliases)
        if self.binary and (op := _DS_BINARY.fullmatch(rendered)) and op[2] in self.binary:
            args = tuple(_deep_infer(t, expr_env, resolve, known) for t in (op[1], op[3]))
            if any(a.kind in self.structs for a in args):
                if self.open_operators or not all(a.kind in self.structs or a.kind in _calls_NUMERIC for a in args):
                    return self.skip(start, 'incomplete binary operator set')
                return self.resolve(start, 'operator' + op[2], args, ())
        inferred = _deep_infer(rendered, expr_env, resolve, known)
        kind = _ds_type(inferred.kind, aliases, self.known)
        if not kind:
            return self.skip(start, 'unmodelled call') if external else _DValue()
        value = _ds_value(kind, inferred.lvalue)
        return _DValue(value.kind, value.lvalue, inferred.const or value.const)

    def assign(self, pos, name, dest, src, initializing, rhs_text):
        if not dest.kind:
            return
        if dest.const and not initializing:
            self.emit(pos, 'inference', f'cannot assign to const `{name}`')
            return
        if not src.kind or dest.kind == src.kind:
            return
        lhs, rhs = dest.kind, src.kind
        if lhs in _calls_NUMERIC and rhs in _calls_NUMERIC:
            return
        if lhs in ('std::string', 'std::wstring', 'std::string_view'):
            char = 'wchar' if lhs == 'std::wstring' else 'char'
            if rhs in (char + '*', 'const ' + char + '*') or (rhs in _calls_NUMERIC and not initializing):
                return
            if {lhs, rhs} == {'std::string', 'std::string_view'}:
                return
            if _dexpr_zero.fullmatch(rhs_text.strip()):
                return  # a null pointer constant
        if '<' in lhs or '<' in rhs:
            self.skip(pos, 'unmodelled assignment')
            return
        if lhs.endswith('*') or lhs == 'std::nullptr_t':
            if rhs == 'std::nullptr_t':
                return
            if rhs.endswith('*'):
                self.skip(pos, 'pointer conversion')
                return
            if rhs in ('int32', 'uint32', 'int64', 'uint64') and not src.lvalue:
                if not re.fullmatch(r'[1-9]\d*[uUlL]*', rhs_text.strip()):
                    self.skip(pos, 'possible null pointer constant')
                    return
        if lhs == 'bool' and rhs.endswith('*'):
            return
        self.emit(pos, 'inference', f'cannot assign `{rhs}` to `{name}` of type `{lhs}`')

    def local_lambda(self, start, end, name, env, aliases, returns):
        if self.in_template:
            return self.skip(start, 'unsupported local lambda')
        if capture := _DS_REF_LAMBDA.match(self.text, start, end):
            body = capture.end()
            if matching_bracket(self.text, body - 1, '{', '}', end) != end - 1:
                return self.skip(start, 'unsupported lambda initializer')
            # A concrete [&] body sees the declaration scope, even if it is never called.
            fn = _DFunction(name, (), (), 'auto', 0, body=self.raw[body:end - 1], offset=start)
            self.starts[start] = body
            self.body(_DMatch(fn, (), 'auto'), start, (env, aliases))
            if (start, ()) not in self.results:
                return _DValue()  # budget skip: never retry in the global scope
            returns.extend(None for _ in re.finditer(r'\breturn\b', self.text[body:end - 1]))
            return _DSLambda(fn=fn)
        m = _DS_LAMBDA.fullmatch(self.text, start, end)
        if not m:
            return self.skip(start, 'unsupported local lambda')
        prefix = 'template' + m['types'] + ' ' if m['types'] else ''
        head = prefix + (m['result'] or 'auto') + ' ' + name
        body, stop = m.span('body')
        fn = _ds_signature(head, m['args'], aliases, self.known, self.raw[body:stop], start)
        root = m['root']
        if (not fn or not fn.templates or fn.variadic or not all(fn.names) or len(set(fn.names)) != len(fn.names)
                or (root not in fn.names and not root.isdigit() and root not in ('true', 'false'))):
            return self.skip(start, 'unsupported local lambda signature or return')
        self.starts[start] = body
        returns.append(None)  # account for the nested return, not a return type of the enclosing function
        return _DSLambda(fn=fn)

    def statement(self, start, end, env, aliases, returns, prefix=''):
        text = self.text
        if end - start > 8192:
            self.skip(start, 'statement budget')
            returns.append((_DValue(), ''))
            return
        source = text[start:end].rstrip()
        if word_here(text, start, 'static_assert'):
            assertion, types = self.expr_scope(self.raw[start:end], env, aliases)
            ok = _deep_static_assert(assertion, env, types, self.known,
                                     constants=self.constants if env is self.globals else {})
            if ok is False:
                self.emit(start, 'inference', 'static assertion failed')
            elif ok is None:
                self.skip(start, 'unsupported static assertion')
            return
        if not source:
            return
        if _ds_alias(source, aliases, self.known):
            bound = _DS_LAST.search(source.partition('=')[0])
            if bound and isinstance(env.get(bound[1]), _DSLambda):
                env[bound[1]] = self.skip(start, 'lambda hidden by local type')
            return
        if word_here(text, start, 'using'):
            env[source.rsplit('::', 1)[-1].strip()] = self.skip(start, 'local using declaration')
            return
        if word_here(text, start, 'return'):
            at = skip_space(text, start + 6, end)
            value = self.expr(at, end, env, aliases) if at < end else _DValue('void')
            if not value.kind and self.closed and not self.in_template:
                name = text[at:end].strip()
                if (re.fullmatch(r'[a-z]\w*', name) and name not in env and name not in aliases and
                        name not in self.api and name not in self.declared and name not in self.known and
                        name not in KEYWORDS and name not in self.functions and name not in self.blocked):
                    self.bare[name] = at
            returns.append((value, self.raw[at:end]))
            return
        pieces = (_deep_split(source) or ()) if not prefix and ',' in source else ()
        if len(pieces) > 1:
            first = re.split(r'[=({\[]', pieces[0], maxsplit=1)[0].strip()
            base, first_name = _ds_decl(first, aliases, self.known)
            if first_name and base:
                shared = first[:-len(first_name)].rstrip(' *&\t\n') + ' '
                cursor = start
                for index, piece in enumerate(pieces):
                    where = text.find(piece, cursor, end)
                    if where < 0:
                        self.skip(start, 'unmapped declaration')
                        return
                    cursor = where + len(piece)
                    self.statement(where, cursor, env, aliases, returns, shared if index else ' ')
                return
        lhs = _DS_ASSIGN.split(source, maxsplit=1)[0]
        declaration = _DS_DECLARATOR_END.split(lhs, maxsplit=1)[0].rstrip()
        kind, name = _ds_decl(_DS_CONSTEXPR.sub('const', prefix + declaration), aliases, self.known)
        if name and kind:
            rest = source[len(declaration):].lstrip()
            if env is self.globals:
                self.constants.pop(name, None)
                integer = re.fullmatch(r'const (u?)int(8|16|32|64)', kind)
                literal = self.raw[start + len(declaration):end].strip()
                if integer and re.fullmatch(r'=\s*-?(?:0|[1-9][0-9]{0,18})', literal):
                    n = int(literal[1:])
                    limit = 1 << (int(integer[2]) - (not integer[1]))
                    if (0 if integer[1] else -limit) <= n < min(limit, 1 << 63):
                        self.constants[name] = n
            if rest.startswith('['):
                env[name] = self.skip(start, 'array declarator')
                return
            if rest.startswith('(') and (name in self.functions or isinstance(env.get(name), _DSLambda)):
                env[name] = self.skip(start, 'block function declaration')
                return
            env[name] = _DValue()  # a name already shadows inside its own initializer
            value = _DValue()
            if rest.startswith('='):
                at = skip_space(text, start + len(source) - len(rest) + 1, end)
                if kind == 'auto' and env is not self.globals and text[at:at + 1] == '[':
                    env[name] = self.local_lambda(at, start + len(source), name, env, aliases, returns)
                    return
                value = self.expr(at, end, env, aliases)
            elif rest.startswith(('(', '{')):
                at = start + len(source) - len(rest)
                value = self.expr(at, end, env, aliases)
            if re.search(r'\bauto\b', kind):
                if not value.kind:
                    if value is not _DS_REJECTED:
                        self.skip(start, 'undeduced initializer')
                    return
                if value.kind == 'void':
                    self.emit(start, 'inference', f'cannot initialize `{name}` from void')
                    return
                if '*' in kind and not value.kind.endswith('*'):
                    self.skip(start, 'auto pointer deduction')
                    return
                const = kind.startswith('const ') and '*' not in kind or kind.endswith('&') and value.const
                if kind.startswith('const auto*') and not value.kind.startswith('const '):
                    value = _DValue('const ' + value.kind)
                ref = kind[len(kind.rstrip('&')):]
                if kind == 'auto&&' and value.lvalue:
                    ref = '&'
                if ref and not value.lvalue and value.kind.endswith('*') and '"' in self.raw[at:end]:
                    ref = None  # A decayed literal lost its array extent.
                env[name] = _DValue(value.kind, True, const, ref)
                self.report['inferred'] += 1
            else:
                env[name] = _ds_value(kind, True)
                if rest.startswith('='):
                    self.assign(start, name, env[name], value, True, rest[1:])
            return
        if first_word(source) not in env and first_word(source) not in NOT_A_STATEMENT_HEAD:
            pointer = re.search(r'\(\s*[*&]+\s*(\w+)\s*\)', lhs)
            if pointer and isinstance(env.get(pointer[1]), _DSLambda):
                env[pointer[1]] = self.skip(start, 'unsupported local declarator')
                return
            hidden = _ds_opaque_name(pieces[0] if pieces else lhs)
            if hidden or (name and isinstance(env.get(name), _DSLambda)):
                env[hidden or name] = self.skip(start, 'unsupported local type')
                for piece in pieces[1:]:
                    if extra := _DS_LAST.search(re.split(r'[=({\[]', piece, maxsplit=1)[0]):
                        env[extra[1]] = _DValue()
                return
            if (declaration not in self.functions and declaration not in self.api
                    and declaration not in ('sizeof', 'alignof', 'noexcept', 'decltype')
                    and (paren := re.fullmatch(r'\w+\s*\(\s*(\w+)\s*\)\s*', lhs)) and paren[1] in env):
                env[paren[1]] = self.skip(start, 'possible parenthesized declaration')
                return
        if len(lhs) < len(source) and re.fullmatch(r'\w+(?:\s*(?:\.|->)\s*\w+)*\s*', lhs):
            dest = self.expr(start, start + len(lhs), env, aliases)
            value = self.expr(start + len(lhs) + 1, end, env, aliases)
            self.assign(start, lhs.strip(), dest, value, False, source[len(lhs) + 1:])
        else:
            self.expr(start, end, env, aliases)

    def walk(self, start, end, env, aliases, returns, depth=0, single=False):
        text = self.text
        at = skip_space(text, start, end)
        while at < end:
            self.work -= 1
            if depth > 32 or self.work <= 0:
                returns.append((self.skip(at, 'statement nesting or work budget'), ''))
                return end
            if label := _DS_LABEL.match(text, at, end):
                at = skip_space(text, label.end(), end)
                continue
            if word_here(text, at, 'case'):
                returns.append((self.skip(at, 'complex case label'), ''))
                return end
            if text[at] == '{':
                close = matching_bracket(text, at, '{', '}', end)
                self.walk(at + 1, close, env.copy(), aliases.copy(), returns, depth + 1)
                at = close + 1
            elif constexpr := _DS_IF_CONSTEXPR.match(text, at, end):
                live = constexpr[1] == 'true'
                at = skip_space(text, self.branch(constexpr.end(), end, env, aliases, returns, depth, live), end)
                if word_here(text, at, 'else'):
                    at = self.branch(at + 4, end, env, aliases, returns, depth, not live)
            elif control := _DS_CONTROL.match(text, at, end):
                close = matching_bracket(text, control.end() - 1, '(', ')', end)
                scope, types = env.copy(), aliases.copy()
                part = skip_space(text, control.end(), close)
                while part < close:
                    tail = statement_tail(text, part, close)
                    stop = tail - 1 if text[tail - 1] == ';' else tail
                    if control[1] == 'for' and (colon := re.search(r'(?<!:):(?!:)', text[part:stop])):
                        # Range elements need the range's iterator type; never inherit a shadowed outer value.
                        for ident in identifiers(text, part, part + colon.start()):
                            scope[ident[0]] = _DValue()
                        self.skip(part, 'range loop')
                    else:
                        self.statement(part, stop, scope, types, returns)
                    part = skip_space(text, tail, close)
                at = self.walk(close + 1, end, scope.copy(), types.copy(), returns, depth + 1, True)
                at = skip_space(text, at, end)
                if control[1] == 'if' and word_here(text, at, 'else'):
                    at = self.walk(at + 4, end, scope, types, returns, depth + 1, True)
            elif first_word(text[at:min(end, at + 12)]) in ('defer', 'try', 'do'):
                at = self.walk(IDENT.match(text, at).end(), end, env.copy(), aliases.copy(), returns, depth + 1, True)
            else:
                tail = statement_tail(text, at, end)
                self.statement(at, tail - 1 if text[tail - 1] == ';' else tail, env, aliases, returns)
                at = tail
            if single:
                return at
            at = skip_space(text, at, end)
        return at

    def scalar_variable(self, pos):
        """Whether the member at `pos` is read directly off a variable declared with a scalar type or as
        `auto k = <literal>`: the one shape a discarded arm still rejects. `f(1).a()`, `s.v.a()` and `auto k = f(1)`
        compile there."""
        text = self.text
        dot = text.rfind('.', 0, pos)
        if dot < 0 or text[dot + 1:pos].strip():
            return False
        recv = re.search(r'(?<![\w.>:)\]])\s*([A-Za-z_]\w*)\s*$', text[max(0, dot - 128):dot])
        if not recv:
            return False
        name = re.escape(recv[1])
        decls = list(re.finditer(rf'(?<![\w.])(?:const\s+)?([A-Za-z_][\w:]*)\s+{name}\s*(?:=\s*([^;,]*))?[;,]',
                                 text[max(0, dot - 20000):dot]))
        if not decls:
            return False
        kind, init = decls[-1][1], (decls[-1][2] or '').strip()
        return kind in _calls_NUMERIC or (kind == 'auto' and bool(
            re.fullmatch(r"[-+]?(?:\d[\w.']*|\.\d[\w']*)|true|false|'[^']*'", init)))

    def branch(self, start, end, env, aliases, returns, depth, live):
        """One arm of a literal `if constexpr` outside a template. A discarded arm is not compiled, but its non-class
        member accesses are still rejected: walk it for those only, and keep its returns out of the function's."""
        if live:
            return self.walk(start, end, env.copy(), aliases.copy(), returns, depth + 1, True)
        self.discarded += 1
        try:
            return self.walk(start, end, env.copy(), aliases.copy(), [], depth + 1, True)
        finally:
            self.discarded -= 1

    def unsafe_body(self, start, end, templates):
        return any(templates or not _DS_IF_CONSTEXPR.match(self.text, m.start(), end)
                   for m in _DS_UNSAFE_BODY.finditer(self.text, start, end))

    def body(self, match, pos, scope=None):
        fn = match.fn
        key = fn.offset, match.bindings
        if key in self.results:
            return self.results[key]
        if key in self.active or len(self.active) >= 16:
            return self.skip(pos, 'recursive or deep instantiation')
        if fn.offset not in self.starts:
            return self.skip(pos, 'body unavailable')
        self.body_budget -= len(fn.body)
        if self.body_budget < 0 or self.work <= 0 or (fn.templates and self.report['instantiated'] >= 1024):
            return self.skip(pos, 'body or instantiation budget')
        self.active.add(key)
        outer, self.in_template = self.in_template, bool(fn.templates)
        try:
            result = self.check_body(match, pos, scope)
            self.results[key] = result
            return result
        finally:
            self.in_template = outer
            self.active.remove(key)

    def check_body(self, match, pos, scope=None):
        fn = match.fn
        start = self.starts[fn.offset]
        end = start + len(fn.body)
        result = _ds_value(match.result) if 'auto' not in match.result else _DValue()
        if fn.templates:
            self.report['instantiated'] += 1
        if (self.unsafe_body(start, end, fn.templates) or '#' in self.text[start:end] or
                re.search(r'\busing\s+namespace\b|\bauto\s*&*\s*[\[(]', self.text[start:end])):
            self.skip(start, 'unsupported body or discarded branch')
            return result
        values, types = scope if scope is not None else (_DScope(self.globals), self.aliases)
        env, aliases = values.copy(), types.copy()
        aliases.update(match.bindings)
        for name, kind in zip(fn.names, match.params):
            if name:
                env[name] = _ds_value(kind, True)
        if fn.templates:
            def resolve(name, args, explicit=()):
                if name not in self.functions or name in env:
                    return _DValue()
                kinds = tuple(_ds_type(t, aliases, self.known) for t in explicit)
                return self.resolve(start, name, tuple(args), kinds)

            errors = _deep_validate_instance(match, self.validation_types, resolve)
            if errors:
                types = ', '.join(t for _, t in match.bindings)
                for reason in errors:
                    self.emit(pos, 'template', f'in `{fn.name}<{types}>`: {reason}')
                return _DS_REJECTED
        returns = []
        self.walk(start, end, env, aliases, returns)
        if result.kind:
            if fn.templates and not match.result.endswith('&'):
                for value, expr in returns:
                    if _ds_bad_return(result.kind, value.kind, expr, self.functions):
                        types = ', '.join(t for _, t in match.bindings)
                        self.emit(pos, 'template', f'in `{fn.name}<{types}>`: cannot return `{value.kind}` as `{result.kind}`')
                        return _DS_REJECTED
            return result
        # An unparsed statement can hide a return. Absence in the walk alone never proves void.
        if len(returns) != len(re.findall(r'\breturn\b', self.text[start:end])):
            return self.skip(start, 'unparsed return')
        returns = [item[0] for item in returns if item is not None]
        if match.result != 'auto' or any(not value.kind for value in returns):
            return self.skip(start, 'undeduced return')
        kinds = sorted({v.kind for v in returns})
        if len(kinds) > 1:
            self.emit(fn.offset, 'template' if fn.templates else 'inference',
                      f'inconsistent auto return types for `{fn.name}`: ' + ', '.join(kinds))
            return _DS_REJECTED
        self.report['inferred'] += 1
        return _DValue(kinds[0] if kinds else 'void')

    def run(self):
        self.index()
        for start, end in self.initializers:
            self.statement(start, end, self.globals, self.aliases, [])
        for groups in self.functions.values():
            for group in groups.values():
                for fn in group:
                    if not fn.templates and fn.offset in self.starts:
                        self.body(_DMatch(fn, fn.params, fn.result), fn.offset)
        if self.bare:
            # Any second occurrence could be a declaration outside our grammar.
            for m in identifiers(self.text):
                if m[0] in self.bare and self.bare[m[0]] != m.start():
                    del self.bare[m[0]]
            for name, at in self.bare.items():
                self.emit(at, 'inference', f'undeclared identifier `{name}` in return expression')


def _ds_duplicate(finding, existing):
    for item in existing:
        if item.rule == 'redeclared' and finding.message.startswith('duplicate definition of '):
            if item.message.startswith('`' + finding.message.split('`')[1] + '` is already declared'):
                return True
        elif item.rule in ('call-type', 'arity'):
            name = item.message.partition('(')[0]
            if f'`{name}(' in finding.message and 'no matching' in finding.message:
                return True
        elif item.rule == 'stmt' and ' prefix is not supported' in item.message:
            # `return u8"a";` masks to `u8000`: the prefix finding already names it.
            if finding.message.startswith('undeclared identifier `' + item.message.split('`')[1]):
                return True
        elif item.rule == 'member':
            field = item.message.partition('`')[2].partition('`')[0].removesuffix('()')
            if f'no member `{field}`' in finding.message:
                return True
        elif item.rule == 'type-literal' and finding.message.startswith('cannot assign'):
            if any(f'`{name}`' in finding.message for name in re.findall(r'`(\w+)` is declared', item.message)):
                return True
    return False


def deep_analyze(unit, state):
    """Return mapped semantic findings and per-unit counters, without mutating ordinary lint state."""
    analysis = _DSemantics(unit, state)
    try:
        analysis.run()
    except RecursionError:
        analysis.skip(0, 'analysis recursion budget')
    prior = {}
    for item in state.get('deep_existing', ()):
        prior.setdefault((item.file, item.line), []).append(item)
    findings = [item for key, item in sorted(analysis.findings.items())
                if not _ds_duplicate(item, prior.get(key[:2], ()))]
    return findings, analysis.report

# ---- expression analysis ----------------------------------------------------

# ---- deep checks: expression types ----------------------------------------

_dexpr_integers = frozenset("bool char wchar int8 int16 int32 int64 uint8 uint16 uint32 uint64".split())
_dexpr_numbers = _dexpr_integers | {"float32", "float64"}
_dexpr_types = _dexpr_numbers | {
    "void", "aint8", "aint16", "aint32", "aint64", "std::nullptr_t",
    "std::string", "std::wstring", "std::string_view", "std::any",
}
_dexpr_containers = frozenset("std::" + n for n in
    "vector array deque list stack queue map unordered_map set unordered_set".split())
_dexpr_templates = _dexpr_containers | {
    "std::optional", "std::pair", "std::tuple", "std::variant", "std::unique_ptr",
    "std::shared_ptr", "std::weak_ptr", "std::initializer_list",
}
_dexpr_alias = {"int": "int32", "float": "float32", "double": "float64", "wchar_t": "wchar"}
_dexpr_casts = {"static_cast", "reinterpret_cast", "const_cast", "dynamic_cast", "std::bit_cast", "__bit_cast"}
_dexpr_math = {
    1: frozenset("sin cos tan asin acos atan sinh cosh tanh asinh acosh atanh sqrt cbrt exp log log2 log10 "
                 "floor ceil round fabs".split()),
    2: frozenset("atan2 pow hypot fmod fmin fmax copysign nextafter".split()),
    3: {"lerp"},
}
_dexpr_prec = {op: level for level, group in enumerate((
    "||", "&&", "|", "^", "&", "== !=", "< > <= >=", "<=>", "<< >>", "+ -", "* / %",
), 1) for op in group.split()}
_dexpr_name = re.compile(r"[a-zA-Z_]\w*")
# Keep a pp-number whole (even malformed 0xe+1), but leave adjacent '>'s
# separate until the parser knows whether it is closing template arguments.
_dexpr_token = re.compile(
    r"[a-zA-Z_]\w*|" + _PP_NUMBER + r"|"
    r"<=>|<<=|>>=|::|->|\+\+|--|&&|\|\||<<|[<>!=+*/%&^|-]=|\S")
_dexpr_int = re.compile(r"(0x[\da-f]+|0b[01]+|0[0-7]*|[1-9]\d*)(u(?:ll?)?|ll?u?)?", re.ASCII)
_dexpr_float = re.compile(
    r"(?:(?:\d+\.\d*|\.\d+)(?:e[+-]?\d+)?|\d+e[+-]?\d+|"
    r"0x(?:[\da-f]+(?:\.[\da-f]*)?|\.[\da-f]+)p[+-]?\d+)f?", re.ASCII)
_dexpr_zero = re.compile(r"0(?:[xXbB]0)?(?:'?0)*(?:[uU](?:[lL]{1,2})?|[lL]{1,2}[uU]?)?")


class _dexpr_skip(Exception):
    """Not in the bounded expression grammar; never infer from a prefix."""


def _dexpr_number(token):
    s = token.lower()
    if "'" in s:
        digits = "0123456789abcdef" if s.startswith("0x") else "0123456789"
        for i, c in enumerate(s):
            if c == "'" and (not i or i+1 == len(s) or s[i-1] not in digits or s[i+1] not in digits):
                raise _dexpr_skip
        s = s.replace("'", "")
    if _dexpr_float.fullmatch(s):
        literal = s.removesuffix("f")
        try:
            magnitude = float.fromhex(literal) if s.startswith("0x") else float(literal)
        except (ValueError, OverflowError):
            raise _dexpr_skip from None
        if magnitude == float("inf") or (s.endswith("f") and magnitude >= 2**128 - 2**103):
            raise _dexpr_skip
        return "float32" if s.endswith("f") else "float64"
    match = _dexpr_int.fullmatch(s)
    if not match:
        raise _dexpr_skip
    digits, suffix = match.groups("")
    radix = 16 if s.startswith("0x") else 2 if s.startswith("0b") else 8 if s.startswith("0") else 10
    if len(digits) > 66:
        raise _dexpr_skip
    value = int(digits, radix)
    # LLP64: L alone does not force 64 bits. A nondecimal can also fit
    # the unsigned type of the same width before it needs a wider type.
    for width in (32, 64):
        if width == 32 and "ll" in suffix:
            continue
        if "u" not in suffix and value < 1 << (width - 1):
            return f"int{width}"
        if ("u" in suffix or radix != 10) and value < 1 << width:
            return f"uint{width}"
    raise _dexpr_skip


def _dexpr_tokens(text):
    if len(text) > 16384 or text.count("'") > 256:
        raise _dexpr_skip
    tokens, starts, ends, stack = [], [], {}, []
    try:
        for kind, a, b in lex(text):
            if kind == "literal":
                if tokens and tokens[-1] in ("L", "R", "LR") and starts[-1] + len(tokens[-1]) == a:
                    tokens.pop()
                    a = starts.pop()
                starts.append(a)
                tokens.append(text[a:b])
            elif kind == "code":
                for m in _dexpr_token.finditer(text, a, b):
                    starts.append(m.start())
                    tokens.append(m[0])
            if len(tokens) > 1024:
                raise _dexpr_skip
    except ValueError:  # lexical errors belong to the input layer
        raise _dexpr_skip from None
    for i, t in enumerate(tokens):
        if t in ("(", "[", "{"):
            stack.append(i)
        elif t in (")", "]", "}"):
            if not stack or tokens[stack[-1]] != {")": "(", "]": "[", "}": "{"}[t]:
                raise _dexpr_skip
            ends[stack.pop()] = i
    if stack:
        raise _dexpr_skip
    return tokens + ["", ""], starts, ends


def _dexpr_common(a, b):
    if a not in _dexpr_numbers or b not in _dexpr_numbers:
        return ""
    for kind in ("float64", "float32", "uint64", "int64", "uint32"):
        if kind in (a, b):
            return kind
    return "int32"


def _dexpr_ref(kind):
    """Separate the object's const from any const below a pointer."""
    if kind.endswith("* const"):
        return _DValue(kind[:-6], True, True)
    if kind.startswith("const ") and not kind.endswith("*"):
        return _DValue(kind[6:], True, True)
    return _DValue(kind, True)


def _dexpr_cast(kind):
    value = _dexpr_ref(kind.rstrip("&"))
    if kind.endswith("&&"):
        return _DValue(value.kind, False, value.const)
    if kind.endswith("&"):
        return value
    scalar = value.kind in _dexpr_numbers or value.kind.endswith("*")
    return _DValue(value.kind, False, value.const and not scalar)


def _dexpr_qualify(kind, const):
    if not const or kind.endswith(("&", "* const")):
        return kind
    if kind.endswith("*"):
        return kind + " const"
    return kind if kind.startswith("const ") else "const " + kind


def _dexpr_address(value):
    if not value.kind or not value.lvalue or value.kind.endswith("]"):
        return _DValue()
    return _DValue(_dexpr_qualify(value.kind, value.const) + "*")


def _dexpr_unary(op, value):
    kind = value.kind
    if not kind:
        return _DValue()
    if op == "&":
        return _dexpr_address(value)
    if op == "*" and kind.endswith("*") and kind not in ("void*", "const void*"):
        return _dexpr_ref(kind[:-1])
    if kind in _dexpr_numbers or kind.endswith("*") or kind == "std::nullptr_t":
        if op == "!":
            return _DValue("bool")
        if op == "+" and kind.endswith("*"):
            return _DValue(kind)
        if op in ("+", "-") or (op == "~" and kind in _dexpr_integers):
            return _DValue(_dexpr_common(kind, kind))
        if op in ("++", "--") and value.lvalue and not value.const and kind not in ("bool", "std::nullptr_t"):
            return value
    return _DValue()


def _dexpr_binary(op, left, right):
    a, b = left.kind, right.kind
    if not a or not b:
        return _DValue()
    if op == "?:" and a == b:
        both = left.lvalue and right.lvalue
        return _DValue(a, both, both and (left.const or right.const))
    comparison = op in ("==", "!=", "<", ">", "<=", ">=")
    common = _dexpr_common(a, b)
    if common:
        if op == "<=>":
            return _DValue("std::partial_ordering" if common.startswith("float") else "std::strong_ordering")
        if comparison or op in ("&&", "||"):
            return _DValue("bool")
        if op in ("%", "&", "|", "^", "<<", ">>") and common.startswith("float"):
            return _DValue()
        if op in ("<<", ">>"):
            return _DValue(_dexpr_common(a, a))
        return _DValue(common)
    for string, char in (("std::string", "char"), ("std::wstring", "wchar")):
        if string in (a, b):
            other = a if b == string else b
            if other in (string, "const " + char + "*", char + "*"):
                if comparison:
                    return _DValue("bool")
                if op in ("+", "?:"):
                    return _DValue(string)
            if op == "+" and other == char:
                return _DValue(string)
    if op in ("&&", "||") and all(k in _dexpr_numbers or k.endswith("*") or k == "std::nullptr_t" for k in (a, b)):
        return _DValue("bool")
    if a.endswith("*") and b.endswith("*"):
        if comparison:
            return _DValue("bool")
        if op == "-" and a == b and a not in ("void*", "const void*"):
            return _DValue("int64")
        if op == "?:" and not (a.endswith("**") or b.endswith("**")):
            x, y = a.removeprefix("const "), b.removeprefix("const ")
            if x == y or "void*" in (x, y):
                return _DValue(("const " if x != a or y != b else "") + (x if x == y else "void*"))
    if "std::nullptr_t" in (a, b):
        other = a if b == "std::nullptr_t" else b
        if other.endswith("*") or other == "std::nullptr_t":
            if op == "?:":
                return _DValue(other)
            if op in ("==", "!="):
                return _DValue("bool")
    if op == "+" and a in _dexpr_integers:
        a, b = b, a
    if op in ("+", "-") and a.endswith("*") and a not in ("void*", "const void*") and b in _dexpr_integers:
        return _DValue(a)
    return _DValue()


def _dexpr_builtin(name, args, explicit):
    n = len(args)
    first = args[0] if n else _DValue()
    if name in _dexpr_casts and len(explicit) == n == 1:
        return _dexpr_cast(explicit[0])
    if name in ("std::min", "std::max", "std::clamp") and n == (3 if name == "std::clamp" else 2):
        if len(explicit) == 1 and not explicit[0].endswith("&"):
            return _DValue(_dexpr_ref(explicit[0]).kind, True, True)
        if (not explicit and (first.kind in _dexpr_numbers or first.kind in ("std::string", "std::wstring"))
                and all(a.kind == first.kind for a in args)):
            return _DValue(first.kind, True, True)
    if explicit:
        return _DValue()
    if name.startswith("std::") and n in _dexpr_math and all(a.kind in _dexpr_numbers for a in args):
        if name[5:] in _dexpr_math[n]:
            return _DValue("float64")
        if n == 1 and name in ("std::isnan", "std::isfinite", "std::isinf"):
            return _DValue("bool")
        if n == 1 and name == "std::abs" and first.kind in ("int32", "int64", "float64"):
            return _DValue(first.kind)
    if first.kind in ("aint8", "aint16", "aint32", "aint64") and first.lvalue:
        arity = {"__atomic_load": 1, "__atomic_xchg": 2, "__atomic_xadd": 2, "__atomic_cmpxchg": 3}
        if arity.get(name) == n:
            return _DValue(first.kind[1:])
    if name == "std::move" and n == 1:
        return _DValue(first.kind, False, first.const)
    if name == "std::as_const" and n == 1 and first.lvalue and first.kind:
        return _DValue(first.kind, True, True)
    if name == "std::addressof" and n == 1:
        return _dexpr_address(first)
    if name == "std::format" and n and first.kind in ("std::string", "std::string_view", "const char*", "char*"):
        return _DValue("std::string")
    if n == 1:
        if name == "std::to_string" and (first.kind in _dexpr_numbers or first.kind in ("std::string", "char*", "const char*")):
            return _DValue("std::string")
        if name == "std::to_wstring" and first.kind in _dexpr_numbers:
            return _DValue("std::wstring")
        if name == "std::size" and _dexpr_sized(first.kind):
            return _DValue("int64")
        if name in ("__va_arg", "__is_class", "noexcept"):
            return _DValue("int64" if name == "__va_arg" else "bool")
    if n == 2 and name == "__is_base_of":
        return _DValue("bool")
    if n == 0 and name in ("__asm_rdtsc", "__simd_has_avx", "__simd_has_avx2", "__simd_has_avx512", "__simd_has_avx512bw"):
        return _DValue("int64")
    if n in (1, 2, 3) and first.kind in ("std::string", "std::wstring", "const char*", "const wchar*", "char*", "wchar*"):
        kinds = {"std::stoi": "int32", "std::stol": "int32", "std::stoll": "int64",
                 "std::stoul": "uint32", "std::stoull": "uint64", "std::stof": "float32", "std::stod": "float64"}
        if name in kinds and not (n == 3 and kinds[name].startswith("float")):
            return _DValue(kinds[name])
    return _DValue()


def _dexpr_sized(kind):
    return (kind in ("std::string", "std::wstring", "std::string_view") or
            (kind.endswith(">") and kind.partition("<")[0] in _dexpr_containers))


def _dexpr_member(value, name, args):
    kind = value.kind
    if not args and _dexpr_sized(kind):
        if name == "size":
            return _DValue("int64")
        if name == "empty":
            return _DValue("bool")
    if kind in ("std::string", "std::wstring", "std::string_view"):
        char = "wchar" if kind == "std::wstring" else "char"
        if not args and name == "length":
            return _DValue("int64")
        if not args and name == "c_str" and kind != "std::string_view":
            return _DValue("const " + char + "*")
        if name == "substr" and len(args) in (1, 2):
            return _DValue(kind)
        if name == "[]" and len(args) == 1:
            return _DValue(char, True, value.const or kind == "std::string_view")
    if kind.startswith("std::vector<") and kind.endswith(">"):
        if ((name in ("[]", "at") and len(args) == 1 and args[0].kind in _dexpr_integers) or
                (name in ("front", "back") and not args)):
            return _DValue(kind[len("std::vector<"):-1], True, value.const)
    if name == "[]" and kind.endswith("*") and len(args) == 1 and args[0].kind in _dexpr_integers:
        return _dexpr_unary("*", value)
    return _DValue()


class _dexpr_parser:
    def __init__(self, text, env, resolve, known):
        self.t, self.starts, self.ends = _dexpr_tokens(text)
        self.env, self.resolve, self.known = env, resolve, known
        self.aliases = {}
        self.i = 0

    def name(self, i):
        t = self.t
        start = i
        if t[i] == "::":
            i += 1
        if not _dexpr_name.fullmatch(t[i]):
            raise _dexpr_skip
        i += 1
        while t[i] == "::" and _dexpr_name.fullmatch(t[i+1]):
            i += 2
        return "".join(t[start:i]), i

    def is_type(self, name, full):
        if name in self.env:
            return False
        if self.known is None:  # splitter: test shape, not visibility
            return True
        return (name in self.known or full in self.known or
                (name in _dexpr_types if name == full else name in _dexpr_templates))

    def type_at(self, i, depth):
        t = self.t
        const = t[i] == "const"
        name, i = self.name(i + const)
        full = name = _dexpr_alias.get(name, name)
        if t[i] == "<":
            args, i = self.angles(i, depth + 1)
            full += "<" + ",".join(args) + ">"
        if name in self.aliases and name not in self.env:
            if full != name or not self.aliases[name]:
                raise _dexpr_skip
            full = self.aliases[name]
            if full.endswith("&") and t[i] in ("*", "&", "&&"):
                raise _dexpr_skip
        elif not self.is_type(name, full):
            raise _dexpr_skip
        if t[i] == "const":
            const = True
            i += 1
        parts = [_dexpr_qualify(full, const)]
        while t[i] == "*":
            parts.append("*")
            i += 1
            if t[i] == "const":
                parts.append(" const")
                i += 1
        if t[i] in ("&", "&&"):
            parts.append(t[i])
            i += 1
        return "".join(parts), i

    def angles(self, i, depth=0):
        if depth > 24:
            raise _dexpr_skip
        args = []
        while True:
            i += 1
            if (depth or self.known is None) and self.t[i].isascii() and self.t[i].isdigit():
                arg = self.t[i]  # e.g. std::array<T, 3>
                i += 1
            else:
                arg, i = self.type_at(i, depth)
            args.append(arg)
            if self.t[i] == ">":
                return tuple(args), i + 1
            if self.t[i] != ",":
                raise _dexpr_skip

    def arguments(self, depth):
        end = self.ends[self.i]
        self.i += 1
        args = []
        if self.i != end:
            while True:
                args.append(self.expr(depth + 1))
                if self.i == end:
                    break
                if self.t[self.i] != ",":
                    raise _dexpr_skip
                self.i += 1
        self.i += 1
        return tuple(args)

    def call_or_name(self, depth):
        t = self.t
        name, self.i = self.name(self.i)
        full = _dexpr_alias.get(name, name)
        explicit = ()
        if t[self.i] == "<" and name not in self.env:
            try:
                types, end = self.angles(self.i, 1 if name in _dexpr_templates else 0)
            except _dexpr_skip:
                pass  # '<' can instead be a comparison
            else:
                if t[end] in ("(", "{"):
                    explicit, self.i = types, end
                    full += "<" + ",".join(types) + ">"
        if t[self.i] not in ("(", "{"):
            if name in self.env:
                value = self.env[name]
                if value.kind in self.aliases:
                    kind = self.aliases[value.kind]
                    if not kind or kind.endswith("&"):
                        raise _dexpr_skip
                    obj = _dexpr_ref(kind)
                    return _DValue(obj.kind, value.lvalue, value.const or obj.const)
                return value
            if name in ("true", "false"):
                return _DValue("bool")
            if name in ("null", "nullptr"):
                return _DValue("std::nullptr_t")
            if name == "__va_count":
                return _DValue("int64")
            return _DValue()
        brace = t[self.i] == "{"
        if brace:
            # An aggregate may contain designators and untyped nested lists.
            self.i = self.ends[self.i] + 1
        else:
            args = self.arguments(depth)
        if name in self.env:
            return _DValue()  # local callable; not the free function of that name
        if name in self.aliases:
            kind = self.aliases[name]
            if brace or not kind or explicit or kind.endswith("&&") or len(args) > 1:
                raise _dexpr_skip
            return _dexpr_cast(kind)
        if self.is_type(_dexpr_alias.get(name, name), full):
            if not brace and full in _dexpr_numbers and len(args) > 1:
                return _DValue()
            return _DValue(full)
        if brace:
            return _DValue()
        if name in _dexpr_casts or name in ("noexcept", "__is_class", "__is_base_of", "__va_arg"):
            return _dexpr_builtin(name, args, explicit)
        tail = t[self.i]
        if tail not in _dexpr_prec and tail not in ("", ",", ")", "]", ".", "->", "[", "++", "--", "?", ":"):
            raise _dexpr_skip
        if self.resolve is None:  # assertion context has no overload or xvalue facts
            raise _dexpr_skip
        result = self.resolve(name, args, explicit)
        return result if result.kind else _dexpr_builtin(name, args, explicit)

    def layout(self, depth):
        op = self.t[self.i]
        self.i += 1
        if self.t[self.i] == "(":
            end = self.ends[self.i]
            try:
                kind, pos = self.type_at(self.i + 1, 0)
            except _dexpr_skip:
                pos = -1
            if pos == end:
                self.i = end + 1
                if _dexpr_ref(kind.rstrip("&")).kind == "void":
                    raise _dexpr_skip
                return _DValue("uint64")
        if op == "alignof":
            raise _dexpr_skip
        operand = self.expr(depth + 1, 12)  # sizeof also accepts one unary expression
        return _DValue("uint64") if operand.kind and operand.kind != "void" else _DValue()

    def primary(self, depth):
        t, i = self.t, self.i
        tok = t[i]
        if tok in ("sizeof", "alignof"):
            return self.layout(depth)
        if tok == "(":
            end = self.ends[i]
            try:
                kind, pos = self.type_at(i+1, 0)
            except _dexpr_skip:
                pos = -1
            self.i += 1
            if pos == end:
                self.i = end + 1
                self.expr(depth + 1, 12)  # one cast operand, not the following binary expression
                return _dexpr_cast(kind)
            value = self.expr(depth + 1)
            if self.i != end:
                raise _dexpr_skip
            self.i += 1
            return value
        if tok in ("+", "-", "!", "~", "*", "&", "++", "--"):
            self.i += 1
            return _dexpr_unary(tok, self.expr(depth + 1, 12))
        if tok.endswith('"'):
            wide = tok.startswith("L")
            while t[self.i].endswith('"'):
                if t[self.i].startswith("L") != wide:
                    raise _dexpr_skip
                self.i += 1
            # By-value decay. Whole-array reference deduction needs the extent.
            return _DValue("const wchar*" if wide else "const char*")
        if tok.startswith(("'", "L'")):
            if not re.fullmatch(r"L?'(?:[^'\\]|\\(?:[abfnrtv0?'\"\\]|x[0-9a-fA-F]+))'", tok):
                raise _dexpr_skip
            self.i += 1
            return _DValue("wchar" if tok.startswith("L") else "char")
        if tok and (tok[0].isdigit() or tok.startswith(".")):
            self.i += 1
            return _DValue(_dexpr_number(tok))
        if tok == "{":
            self.i = self.ends[i] + 1
            return _DValue()
        return self.call_or_name(depth)

    def pointer_zero(self, value, other, start, end):
        # Only a literal zero bridges integers and pointers, never an
        # integer variable or even an expression known to yield zero.
        if value.kind in _dexpr_integers and (other.kind.endswith("*") or other.kind == "std::nullptr_t"):
            while self.ends.get(start) == end - 1 and self.t[start] == "(":
                start += 1
                end -= 1
            if end == start + 1 and _dexpr_zero.fullmatch(self.t[start]):
                return _DValue("std::nullptr_t")
        return value

    def expr(self, depth=0, minimum=0):
        if depth > 48:
            raise _dexpr_skip
        t, start = self.t, self.i
        value = self.primary(depth)
        while True:
            op = t[self.i]
            if op in (".", "->"):
                if op == "->":
                    value = _dexpr_unary("*", value)
                member, self.i = self.name(self.i + 1)
                if t[self.i] == "(":
                    value = _dexpr_member(value, member, self.arguments(depth))
                else:
                    value = _DValue()
            elif op == "[":
                value = _dexpr_member(value, "[]", self.arguments(depth))
            elif op in ("++", "--"):
                self.i += 1
                value = _DValue(_dexpr_unary(op, value).kind)
            else:
                break
        while True:
            op = t[self.i]
            if op == ">" and t[self.i+1] == ">" and self.starts[self.i+1] == self.starts[self.i] + 1:
                op = ">>"
            level = _dexpr_prec.get(op, -1)
            if level < max(1, minimum):
                break
            pos = self.i
            self.i += 2 if op == ">>" else 1
            right = self.expr(depth + 1, level + 1)
            if op in ("==", "!="):
                value = self.pointer_zero(value, right, start, pos)
                right = self.pointer_zero(right, value, pos + 1, self.i)
            value = _dexpr_binary(op, value, right)
        if minimum == 0 and t[self.i] == "?":
            self.i += 1
            arm = self.i
            left = self.expr(depth + 1)
            if t[self.i] != ":":
                raise _dexpr_skip
            colon = self.i
            self.i += 1
            right = self.expr(depth + 1)
            left = self.pointer_zero(left, right, arm, colon)
            right = self.pointer_zero(right, left, colon + 1, self.i)
            value = _dexpr_binary("?:", left, right)
        return value


def _deep_infer(expr, env, resolve, known):
    """Infer one complete expression; no value evaluation or general overload guesses."""
    try:
        parser = _dexpr_parser(expr, env, resolve, known)
        value = parser.expr()
        if not parser.t[parser.i]:
            return value
    except _dexpr_skip:
        pass
    return _DValue()


def _dexpr_same(p, start, end):
    t = p.t
    if t[start:start+6] != ["std", "::", "is_same_v", "<", "decltype", "("] or t[end-1] != ">":
        raise _dexpr_skip
    close = p.ends[start + 5]
    if t[close+1] != ",":
        raise _dexpr_skip
    target, pos = p.type_at(close + 2, 0)
    if pos != end - 1 or target == "auto":
        raise _dexpr_skip
    p.i = start + 6
    items = t[p.i:close]
    # Decay and xvalue conversion lose information that decltype preserves.
    if any(tok in ("&&", "?", ".", "->", "{") or p.aliases.get(tok, "").endswith("&&") for tok in items):
        raise _dexpr_skip
    if items[:1] != ["sizeof"] and any(tok.endswith('"') for tok in items):
        raise _dexpr_skip
    value = p.expr()
    if p.i != close or not value.kind or value.kind.endswith("]"):
        raise _dexpr_skip
    kind = _dexpr_qualify(value.kind, value.const)
    name = "".join(items)
    if name in p.env:
        ref = p.env[name].decl_ref
        if ref is None:
            raise _dexpr_skip
        kind += ref
    elif value.lvalue:
        kind = kind.rstrip("&") + "&"
    return kind == target


def _dexpr_sizeof(p, start, end):
    t = p.t
    if end < start + 4 or t[start+1] != "(" or p.ends[start+1] != end - 1:
        raise _dexpr_skip
    token = t[start+2]
    if end == start + 4 and token.isascii():
        if token.startswith('"') and token.isprintable() and "\\" not in token:
            return len(token) - 1  # one unescaped ASCII literal, including the terminator
        raw = re.fullmatch(r'R"([^\s()\\"]{0,16})\((.*)\)\1"', token, re.S)
        if raw and raw[1].isprintable():
            return len(raw[2]) + 1  # raw backslashes and line breaks are literal bytes
    kind, pos = p.type_at(start + 2, 0)
    if pos != end - 1:
        raise _dexpr_skip
    kind = _dexpr_ref(kind).kind
    if kind.endswith("*"):
        return 8
    if kind in ("bool", "char", "wchar"):
        return 2 if kind == "wchar" else 1
    if m := re.fullmatch(r"(?:u?int|float)(8|16|32|64)", kind):
        return int(m[1]) // 8
    raise _dexpr_skip


def _dexpr_atom(p, start, end, constants):
    while start < end and p.t[start] == "(" and p.ends[start] == end - 1:
        start += 1
        end -= 1
    if start >= end:
        raise _dexpr_skip
    token = p.t[start]
    if token == "sizeof":
        return _dexpr_sizeof(p, start, end), True
    if end == start + 1:
        if token in ("true", "false"):
            return token == "true", False
        if _dexpr_name.fullmatch(token):
            value = constants.get(token)
            if type(value) is int and -(1 << 63) <= value < 1 << 64:
                return value, p.env.get(token, _DValue()).kind.startswith("uint") or value >= 1 << 63
    negative = token == "-"
    if end == start + 1 + negative:
        token = p.t[start + negative].lower()
        if match := _dexpr_int.fullmatch(token):
            unsigned = _dexpr_number(token).startswith("uint")
            if negative and unsigned:
                raise _dexpr_skip
            digits = match[1]
            value = int(digits, 8 if re.fullmatch(r"0[0-7]+", digits) else 0)
            return (-value if negative else value), unsigned
    raise _dexpr_skip


def _dexpr_condition(p, start, end, constants):
    t = p.t
    negate, allow_comparison = False, True
    while start < end:
        if t[start] == "(" and p.ends[start] == end - 1:
            start += 1
            end -= 1
            allow_comparison = True
        elif t[start] == "!":
            negate = not negate
            start += 1
            allow_comparison = False  # !a == b is not !(a == b)
        else:
            break
    if start >= end:
        raise _dexpr_skip
    if t[start] == "std":
        return negate != _dexpr_same(p, start, end)
    i = start
    while allow_comparison and i < end:
        if t[i] in ("==", "!=", "<", ">", "<=", ">="):
            a, ua = _dexpr_atom(p, start, i, constants)
            b, ub = _dexpr_atom(p, i + 1, end, constants)
            if (a < 0 and ub) or (b < 0 and ua):
                raise _dexpr_skip  # signed/unsigned conversion needs both widths
            return negate != {"==": a == b, "!=": a != b, "<": a < b, ">": a > b,
                              "<=": a <= b, ">=": a >= b}[t[i]]
        i = p.ends.get(i, i) + 1
    return negate != bool(_dexpr_atom(p, start, end, constants)[0])


def _deep_static_assert(source, env, aliases, known, constants=None):
    """Return a proven assertion result or None; env contains types, not values."""
    try:
        p = _dexpr_parser(source, env, None, known)
        p.aliases = aliases
        t = p.t
        if t[:2] != ["static_assert", "("] or p.ends[1] != len(t) - 3:
            return None
        end = p.ends[1]
        if t[end - 2] == "," and t[end - 1].endswith('"'):
            end -= 2
        return _dexpr_condition(p, 2, end, constants or {})
    except _dexpr_skip:
        return None


def _deep_split(text):
    """Original argument slices, or None when the boundaries are uncertain."""
    try:
        p = _dexpr_parser(text, {}, None, None)
        t = p.t
        if not t[0]:
            return ()
        args, start, i, middle = [], 0, 0, 0
        while t[i]:
            if i in p.ends:
                i = p.ends[i] + 1
                continue
            if t[i] == "<" and i and _dexpr_name.fullmatch(t[i-1]):
                standard = i >= 3 and t[i-3:i-1] == ["std", "::"] and "std::" + t[i-1] in _dexpr_templates
                try:
                    types, end = p.angles(i)
                except _dexpr_skip:
                    if standard or (t[i+1] in _dexpr_types and t[i+2] not in ("(", "{")):
                        return None
                else:
                    # Without a symbol table a < b, c > (d) has two readings.
                    strong = standard or any(x in _dexpr_types or x.startswith("const ") or
                                             x.endswith(("*", "&", ">")) for x in types)
                    if strong or t[end] in ("", ",", "::", "{"):
                        i = end
                        continue
                    if len(types) > 1 and t[end] in ("(", "*", "&"):
                        return None
            if t[i] == "?":
                middle += 1
            elif t[i] == ":":
                middle -= 1
                if middle < 0:
                    return None
            elif t[i] == "," and not middle:
                if i == start:
                    return None
                args.append(text[p.starts[start]:p.starts[i]].strip())
                start = i + 1
            i += 1
        if start == i or middle:
            return None
        args.append(text[p.starts[start]:].strip())
        return tuple(args)
    except _dexpr_skip:
        return None

# ---- template deduction -----------------------------------------------------

# ---- function template deduction and selected bodies -----------------------

# Analysis budgets, not compiler limits. Check the expanded spelling too:
# successive defaults such as U = Pair<T,T> can double it at each step.
_dtpl_limit = 2048
_dtpl_depth = 20
_dtpl_ident = re.compile(r'[A-Za-z_]\w*')
_dtpl_number = re.compile(r'(?:[au]?int(?:8|16|32|64)|float(?:32|64)|bool|w?char)')
_dtpl_alias = {'int': 'int32', 'float': 'float32', 'double': 'float64', 'wchar_t': 'wchar',
               'size_t': 'uint64', 'ptrdiff_t': 'int64', 'intptr_t': 'int64', 'uintptr_t': 'uint64'}


class _dtpl_unknown(Exception):
    pass


class _dtpl_mismatch(Exception):
    pass


@dataclass(frozen=True)
class _dtpl_type:
    name: str
    parts: tuple = ()
    const: bool = False
    ref: str = ''

    def outer(self, const=False, ref=''):
        return _dtpl_type(self.name, self.parts, const, ref)

    def spell(self):
        if self.name == '*':
            return self.parts[0].spell() + ('* const' if self.const else '*') + self.ref
        args = '<' + ','.join(p.spell() for p in self.parts) + '>' if self.parts else ''
        return ('const ' if self.const else '') + self.name + args + self.ref

    def depends(self, names):
        return self.name in names or any(p.depends(names) for p in self.parts)


def _dtpl_parse(text, names=()):
    """A type-only grammar. Keep const at each level; never split an expression as a type."""
    if not text or len(text) > _dtpl_limit:
        raise _dtpl_unknown('unknown or oversized template type')
    if text.count('*') > _dtpl_depth:
        raise _dtpl_unknown('pointer nesting budget')
    tokens = re.findall(r'[A-Za-z_]\w*|::|&&|\S', text) + ['']
    i = 0

    def take(token):
        nonlocal i
        if tokens[i] != token:
            return False
        i += 1
        return True

    def parse(depth):
        nonlocal i
        if depth > _dtpl_depth:
            raise _dtpl_unknown('template type nesting budget')
        const = take('const')
        start = i
        while True:
            if not _dtpl_ident.fullmatch(tokens[i]) or tokens[i] in (
                    'const', 'volatile', 'typename', 'decltype', 'auto', 'true', 'false', 'nullptr'):
                raise _dtpl_unknown('unsupported template type')
            i += 1
            if not take('::'):
                break
            if tokens[start] in names:
                raise _dtpl_unknown('dependent qualified name')
        name = ''.join(tokens[start:i])
        parts = []
        if take('<'):
            if name in names or (name.startswith('std::') and name.endswith(('_t', '_v'))):
                raise _dtpl_unknown('template-template or trait argument')
            while True:
                parts.append(parse(depth + 1))
                if take('>'):
                    break
                if not take(',') or len(parts) >= 32:
                    raise _dtpl_unknown('unsupported template argument list')
        elif name not in names:
            name = _dtpl_alias.get(name, name)
            if re.fullmatch(r'u?int(?:8|16|32|64)_t', name):
                name = name[:-2]
        node = _dtpl_type(name, tuple(parts), const or take('const'))
        while take('*'):
            node = _dtpl_type('*', (node,), take('const'))
        if take('&') or take('&&'):
            node = node.outer(node.const, tokens[i - 1])
        return node

    result = parse(0)
    if tokens[i]:
        raise _dtpl_unknown('unsupported declarator')
    return result


def _dtpl_apply(pattern, bound):
    """Substitute whole types, not words. Const over a reference is ignored."""
    if pattern.name in bound:
        value = bound[pattern.name]
        ref = value.ref or pattern.ref
        if '&' in (value.ref, pattern.ref):
            ref = '&'
        node = value.outer(value.const or (pattern.const and not value.ref), ref)
    else:
        parts = tuple(_dtpl_apply(p, bound) for p in pattern.parts)
        if pattern.name == '*' and parts[0].ref:
            raise _dtpl_mismatch('substitution forms a pointer to a reference')
        node = _dtpl_type(pattern.name, parts, pattern.const, pattern.ref)
    if node.name == 'void' and node.ref:
        raise _dtpl_mismatch('substitution forms a reference to void')
    return node


def _dtpl_expand(pattern, bound):
    # Reparse to bound composed depth as well as width before reusing a default.
    return _dtpl_parse(_dtpl_apply(pattern, bound).spell())


def _dtpl_deduce(pattern, actual, infer, bound, exact=False):
    """Match a type-id structurally. Inside <...> even outer qualifiers count."""
    if not pattern.depends(infer):
        if exact and _dtpl_apply(pattern, bound) != actual:
            raise _dtpl_mismatch('fixed type differs inside template argument')
        return
    if pattern.ref:
        if pattern.ref != actual.ref:
            raise _dtpl_mismatch('reference type differs inside template argument')
        actual = actual.outer(actual.const)
    if exact and pattern.const and not actual.const:
        raise _dtpl_mismatch('expected const inside template argument')
    if pattern.name in infer:
        name = pattern.name
        value = actual.outer(actual.const and not pattern.const, actual.ref)
        if name in bound and bound[name] != value:
            raise _dtpl_mismatch(f'{name} deduced as both {bound[name].spell()} and {value.spell()}')
        bound[name] = value
        return
    if pattern.name != actual.name:
        # A nominal class can derive from Box<T>. There is no base graph here.
        if (pattern.name == '*' or actual.name == '*' or _dtpl_number.fullmatch(actual.name)
                or (pattern.name.startswith('std::') and actual.name.startswith('std::'))):
            raise _dtpl_mismatch(f'{actual.spell()} does not match {pattern.spell()}')
        raise _dtpl_unknown('possible base or alias template')
    if len(pattern.parts) != len(actual.parts):
        raise _dtpl_unknown('class template defaults unavailable')
    if actual.ref or (actual.const and not pattern.const):
        raise _dtpl_mismatch('incompatible template argument qualifiers')
    for p, a in zip(pattern.parts, actual.parts):
        _dtpl_deduce(p, a, infer, bound, exact or pattern.name != '*')


def _deep_instantiate(fn, args, explicit):
    """Complete one candidate. Ordinary conversions and ranking follow substitution."""
    names = fn.templates
    if max(len(names), len(explicit), len(fn.params), len(args)) > 64:
        return 'unknown', None, 'template argument budget'
    if (len(set(names)) != len(names) or any(not _dtpl_ident.fullmatch(n) for n in names)
            or (fn.defaults and len(fn.defaults) != len(names)) or any('...' in p for p in fn.params)):
        return 'unknown', None, 'unsupported template parameters'
    if len(explicit) > len(names):
        return 'no-match', None, 'too many explicit template arguments'
    if len(args) < fn.minimum or (not fn.variadic and len(args) > len(fn.params)):
        return 'no-match', None, 'argument count outside parameter range'
    try:
        bound = {n: _dtpl_parse(t) for n, t in zip(names, explicit)}
        infer = set(names[len(explicit):])
        patterns = tuple(_dtpl_parse(p, names) for p in fn.params)
        for pattern, arg in zip(patterns, args):
            if not pattern.depends(infer):
                continue
            # T& and T&& need the literal's lost array extent. Neither an
            # array nor its decayed pointer can deduce a container pattern.
            if (pattern.ref and not arg.lvalue and arg.kind in ('const char*', 'const wchar*')
                    and pattern.name not in _dexpr_containers):
                raise _dtpl_unknown('possible array literal at a reference')
            actual = _dtpl_parse(arg.kind)
            if actual.ref or actual.name == 'void':
                raise _dtpl_unknown('unsupported argument type')
            actual = actual.outer(bool(pattern.ref) and (actual.const or arg.const))
            forwarding = pattern.ref == '&&' and not pattern.const and pattern.name in infer
            if forwarding and arg.lvalue:
                actual = actual.outer(actual.const, '&')
            elif pattern.ref == '&&' and arg.lvalue:
                raise _dtpl_mismatch(f'{pattern.spell()} cannot deduce from an lvalue')
            elif pattern.ref == '&' and not pattern.const and not arg.lvalue:
                raise _dtpl_mismatch(f'{pattern.spell()} needs an lvalue')
            _dtpl_deduce(pattern.outer(pattern.const), actual, infer, bound)
        for i, name in enumerate(names):
            if name in bound:
                continue
            if not fn.defaults or not fn.defaults[i]:
                raise _dtpl_mismatch(f'cannot deduce template parameter {name}')
            default = _dtpl_parse(fn.defaults[i], names)
            if default.depends(names[i:]):
                raise _dtpl_unknown('unresolved template default')
            bound[name] = _dtpl_expand(default, bound)
        params = tuple(_dtpl_expand(p, bound) for p in patterns)
        if any(p.name == 'void' for p in params):
            raise _dtpl_mismatch('parameter has type void after substitution')
        result = fn.result if fn.result == 'auto' else _dtpl_expand(_dtpl_parse(fn.result, names), bound).spell()
        bindings = tuple((name, bound[name].spell()) for name in names)
        return 'ok', _DMatch(fn, tuple(p.spell() for p in params), result, bindings), ''
    except _dtpl_mismatch as exc:
        return 'no-match', None, str(exc)
    except _dtpl_unknown as exc:
        return 'unknown', None, str(exc)

_dtpl_member = re.compile(r'\s*(\.|->)\s*([A-Za-z_]\w*)')
_dtpl_binary = re.compile(r'[+*/%&|^-]')


def _dtpl_variable(kind):
    # Even a named rvalue reference is an lvalue in the body.
    node = _dtpl_parse(kind)
    return _DValue(node.outer().spell(), True, node.const)


def _dtpl_operand(text, env, structs, resolve):
    """Prove fields on a closed receiver, never on an arbitrary identifier suffix."""
    text = text.strip()
    root = _dtpl_ident.match(text)
    if not root or root[0] not in env:
        # Calls are resolved by the source walk at their actual offsets. A
        # speculative call here would also diagnose at the start of the body.
        if '(' in text:
            return _DValue()
        return _deep_infer(text, env, resolve, structs)
    value, i = env[root[0]], root.end()
    while member := _dtpl_member.match(text, i):
        op, field = member.groups()
        kind = value.kind
        if op == '->':
            if not kind.endswith('*'):
                return _DValue()  # possibly operator->
            kind = kind[:-1].removeprefix('const ')
        if field in ('operator', 'template', 'to_bytes', 'from_bytes') or field.startswith('__'):
            return _DValue()
        if text[member.end():].lstrip().startswith('::'):
            return _DValue()
        if _dtpl_number.fullmatch(kind) or (kind in structs and field not in structs[kind]):
            raise _dtpl_mismatch(f'no member `{field}` on type `{kind}`')
        if kind not in structs:
            return _DValue()
        value = _dtpl_variable(structs[kind][field])
        i = member.end()
    return value if i == len(text) else _DValue()


def _dtpl_expression(expr, env, structs, resolve):
    # Only split a *single* outer arithmetic operation. Never treat an operator
    # in a call argument, literal, cast or subscript as the outer operator.
    if len(expr) > _dtpl_limit:
        return _DValue()
    masked = mask_literals(expr)
    if masked.startswith('(') and masked.endswith(')') and masked.count('(') == 1:
        expr = expr[1:-1].strip()
        masked = mask_literals(expr)
    if not re.search(r'[()\[\]?:,=<>!~]', masked):
        ops = list(_dtpl_binary.finditer(masked))
        if len(ops) == 1 and ops[0].start():
            op = ops[0]
            a = _dtpl_operand(expr[:op.start()], env, structs, resolve).kind
            b = _dtpl_operand(expr[op.end():], env, structs, resolve).kind
            if ((a in structs or b in structs)
                    and all(k in structs or _dtpl_number.fullmatch(k) for k in (a, b))):
                raise _dtpl_mismatch(f'operator `{op[0]}` is not defined for `{a}` and `{b}`')
            return _DValue()
    return _dtpl_operand(expr, env, structs, resolve)


def _deep_validate_instance(match, structs, resolve):
    """Check dependent expressions only in the body selected by the caller."""
    fn = match.fn
    if not fn.templates or not fn.body or len(fn.body) > 16384 or fn.body.count("'") > 256:
        return ()
    try:
        body = strip_comments(fn.body).strip()
        if body.startswith('{') and body.endswith('}'):
            body = body[1:-1]
        masked = mask_literals(body)
    except ValueError:
        return ()
    # Outside the straight-line subset, shadowing and discarded statements
    # need a scope/branch decision that cannot be made from a text match.
    if re.search(r'[{}#]|=>|\b(?:if|else|requires|for|while|switch|using|typedef|extern)\b', masked):
        return ()
    env, dependent, reasons = {}, set(fn.templates), []
    for name, param, raw in zip(fn.names, match.params, fn.params):
        if not name:
            continue
        try:
            env[name] = _dtpl_variable(param)
            if _dtpl_parse(raw, fn.templates).depends(fn.templates):
                dependent.add(name)
        except _dtpl_unknown:
            return ()

    start = 0
    for end in re.finditer(';', masked):
        text = body[start:end.start()].strip()
        code = masked[start:end.start()].strip()
        start = end.end()
        if not dependent.intersection(_dtpl_ident.findall(code)):
            continue
        head = re.match(r'return\b\s*|(?:const\s+)?auto\s+([A-Za-z_]\w*)\s*=\s*', code)
        local = head[1] if head else None
        expr = text[head.end():] if head else text
        try:
            result = _dtpl_expression(expr, env, structs, resolve)
            if local and result.kind:
                env[local] = _DValue(result.kind, True, code.startswith('const'))
                dependent.add(local)
        except _dtpl_unknown:
            continue
        except _dtpl_mismatch as exc:
            reasons.append(str(exc))
            if len(reasons) == 8:
                break
    return tuple(dict.fromkeys(reasons))

# ---- overload ranking -------------------------------------------------------

# Overload resolution after deduction. Defaults and lookup belong to declarations;
# only conversions for written arguments participate here.
_drank_small = frozenset(('bool', 'char', 'wchar', 'int8', 'uint8', 'int16', 'uint16'))
_drank_numbers = _drank_small.union(('int32', 'uint32', 'int64', 'uint64', 'float32', 'float64'))
_drank_strings = {'std::string': 'char', 'std::string_view': 'char', 'std::wstring': 'wchar'}
_drank_null = 'std::nullptr_t'
_drank_leaves = _drank_numbers.union(_drank_strings, (_drank_null,))
_drank_invariant = {'std::vector': 1, 'std::deque': 1, 'std::list': 1, 'std::set': 1,
                    'std::unordered_set': 1, 'std::map': 2, 'std::unordered_map': 2}
_drank_nested = {**_drank_invariant, 'std::pair': 2, 'std::optional': 1, '*': 1, 'const': 1}
_drank_exact, _drank_qual, _drank_promo, _drank_standard, _drank_bool, _drank_user, _drank_dots = range(7)
_drank_reject = object()


def _drank_parse(text):
    # One outer pointer level. Keep nested template arguments opaque for identity.
    if not text or len(text) > 512:
        return None
    text = text.strip()
    ref = '&&' if text.endswith('&&') else '&' if text.endswith('&') else ''
    if ref:
        text = text[:-len(ref)].rstrip()
    if text.startswith('out '):
        ref, text = '&', text[4:].lstrip()
    const = text.endswith(' const') or text.endswith('*const')
    if const:
        text = text[:-5].rstrip()
    ptr = text.endswith('*')
    if ptr:
        text = text[:-1].rstrip()
    qualified = text.startswith('const ') or text.endswith(' const')
    if text.startswith('const '):
        text = text[6:].lstrip()
    elif text.endswith(' const'):
        text = text[:-6].rstrip()
    if not ptr:
        const = const or qualified
    if (text in ('', 'auto', 'const', 'volatile') or (text == 'void' and not ptr)
            or not re.fullmatch(r'(?:[a-zA-Z_]\w*::)*[a-zA-Z_]\w*(?:<[^()\[\]]+>)?', text)):
        return None
    return text, qualified if ptr else None, const, ref


def _drank_container(text):
    # These containers have no converting copy constructor. A pair or optional
    # can convert on its own, but not across the enclosing container boundary.
    if text.partition('<')[0] not in _drank_invariant:
        return None

    def known(shape):
        name = shape[0]
        if len(shape) == 1:
            return name in _drank_leaves
        return _drank_nested.get(name) == len(shape) - 1 and all(known(p) for p in shape[1:])

    pattern = _drank_pattern(text, ())
    return pattern[2] if pattern and known(pattern[2]) else None


def _drank_conversion(src, sp, dst, dp, arg):
    # None means unmodelled, not nonviable. In particular we have no class
    # hierarchy, enum underlying types or user conversion declarations here.
    if src == dst and sp == dp:
        return _drank_exact
    if '<' in src or '<' in dst:
        left = _drank_container(src) if sp is None else None
        right = _drank_container(dst) if dp is None else None
        if left and right:
            return _drank_exact if left == right else _drank_reject
        # Sequence count constructors are explicit; unknown classes may convert.
        if (left and dst in _drank_leaves) or (right and src in _drank_leaves):
            return _drank_reject
    if sp is not None:
        if dp is not None:
            if sp and not dp:
                return _drank_reject
            if src == dst:
                return _drank_qual
            if dst == 'void':
                return _drank_standard
            if src == 'void' or (src in _drank_numbers and dst in _drank_numbers):
                return _drank_reject
            return None
        if dst == 'bool':
            return _drank_bool
        if dst in _drank_numbers or dst == _drank_null:
            return _drank_reject
        if _drank_strings.get(dst) == src:
            return _drank_user
        return None
    if src == _drank_null:
        if dp is not None:
            return _drank_standard
        return _drank_reject if dst in _drank_numbers else None
    if src in _drank_numbers:
        if dp is not None or dst == _drank_null:
            # A zero integer literal is a null pointer constant; kind alone
            # does not distinguish it from any other integer prvalue.
            if not arg.lvalue and src in ('int32', 'uint32', 'int64', 'uint64'):
                return None
            return _drank_reject
        if dst in _drank_numbers:
            if (src in _drank_small and dst == 'int32') or (src == 'float32' and dst == 'float64'):
                return _drank_promo
            return _drank_standard
    if src in _drank_strings:
        if dp is None and src == 'std::string' and dst == 'std::string_view':
            return _drank_user
        if dp is not None or dst in _drank_numbers or dst in _drank_strings:
            return _drank_reject
    return None


def _drank_argument(arg, source, target):
    if source is None or target is None:
        return None
    src, sp, const, _ = source
    dst, dp, readonly, ref = target
    rank = _drank_conversion(src, sp, dst, dp, arg)
    if rank is None or rank is _drank_reject:
        return rank
    if ref:
        # Even an lvalue can bind U&& through a converted temporary.
        if rank == _drank_exact:
            if (const or arg.const) and not readonly:
                return _drank_reject
            if ref == '&&' and arg.lvalue:
                return _drank_reject
        if ref == '&' and not readonly and (not arg.lvalue or rank != _drank_exact):
            return _drank_reject
    return rank, ref, readonly


def _drank_compare(a, b):
    # By-value ties with either reference; cv and category only order two refs.
    if a[0] != b[0]:
        return a[0] - b[0]
    if not a[1] or not b[1]:
        return 0
    if a[1] != b[1]:
        return -1 if a[1] == '&&' else 1
    return a[2] - b[2]


def _drank_pattern(text, names, depth=0):
    # Type-only patterns. Packs, dependent aliases, constraints and non-type
    # parameters need information outside this subset.
    parsed = _drank_parse(text)
    if parsed is None or depth >= 8:
        return None
    base, pointee, const, ref = parsed
    if '<' in base:
        head, inner = base[:-1].split('<', 1)
        if head in names:
            return None
        parts = []
        start = level = 0
        for i, ch in enumerate(inner + ','):
            if ch == ',' and not level:
                part = _drank_pattern(inner[start:i], names, depth + 1)
                if part is None or len(parts) >= 32:
                    return None
                parts.append(part)
                start = i + 1
            elif ch == '<':
                level += 1
            elif ch == '>':
                level -= 1
        if level:
            return None
        shape = (head, *parts)
    else:
        shape = ('?', base) if base in names else (base,)
    if pointee is not None:
        shape = ('*', ('const', shape) if pointee else shape)
    if not depth:
        return ref, const, shape
    if ref:
        return None
    return ('const', shape) if const else shape


def _drank_accepts(general, specific):
    # Deduce each pattern from the other, sharing bindings across positions.
    bound = {}

    def accepts(g, s):
        if g[0] == '?':
            return bound.setdefault(g[1], s) == s
        return g[0] == s[0] and len(g) == len(s) and all(
            accepts(x, y) for x, y in zip(g[1:], s[1:]))

    for (gr, gc, g), (sr, sc, s) in zip(general, specific):
        if not accepts(g, s):
            return False
        if gr and sr and g[0] == s[0]:
            if gc and not sc:
                return False
            if gr == '&' and sr == '&&' and s[0] == '?' and not sc:
                return False
    return True


def _drank_better(left, right):
    a, av, ap = left
    b, bv, bp = right
    if a.fn is b.fn and a.fn.templates:
        return None  # conflicting deductions of one declaration
    strict = False
    for x, y in zip(av, bv):
        order = _drank_compare(x, y)
        if order > 0:
            return False
        strict |= order < 0
    if strict:
        return True
    if not a.fn.templates or not b.fn.templates:
        return bool(b.fn.templates)
    if None in ap or None in bp or len(ap) != len(bp):
        return None
    return _drank_accepts(bp, ap) and not _drank_accepts(ap, bp)


def _deep_rank(matches, args):
    """Return the original unique best _DMatch, never a declaration-order guess."""
    count = len(args)
    if count > 128:
        return 'unknown', None
    sources = tuple(_drank_parse(arg.kind) for arg in args)
    viable = []
    for index, match in enumerate(matches):
        if index >= 128:
            return 'unknown', None
        fn, params = match.fn, match.params
        if count < fn.minimum or (count > len(params) and not fn.variadic):
            continue
        if None in sources:
            return 'unknown', None
        ranks = []
        for i, arg in enumerate(args):
            if i >= len(params):
                ranks.append((_drank_dots, '', False))
            else:
                ranks.append(_drank_argument(arg, sources[i], _drank_parse(params[i])))
        if _drank_reject in ranks:
            continue
        if None in ranks:
            return 'unknown', None
        patterns = ()
        if fn.templates:
            if len(fn.templates) > 128:
                return 'unknown', None
            patterns = tuple(_drank_pattern(p, fn.templates) for p in fn.params[:count])
        viable.append((match, ranks, patterns))
    if not viable:
        return 'no-match', None

    # A winner must beat every rival directly. Reference-vs-value ties need
    # not be transitive, so discarding a beaten candidate early is unsound.
    if len(viable) ** 2 * max(1, count) > 262144:
        return 'unknown', None
    uncertain = False
    for candidate in viable:
        unresolved = False
        for other in viable:
            if candidate is other:
                continue
            better = _drank_better(candidate, other)
            if better is False:
                break
            unresolved |= better is None
        else:
            if not unresolved:
                return 'ok', candidate[0]
            uncertain = True
    return ('unknown' if uncertain else 'ambiguous'), None

# ---- command-line interface -------------------------------------------------

__version__ = "0.4.0"

_RULE_DESCRIPTIONS = {
    "pragma": "recommend #pragma once in included source files",
    "cycle": "report unresolved includes and include cycles",
    "balance": "find unbalanced braces, parentheses, and brackets",
    "separator": "find missing or empty separators and empty assignments",
    "undeclared": ("flag unknown names (strict with --deep or explicit selection; possible imports, unknown "
                   "lower-case values and called functions, externs or methods never defined always advisory)"),
    "order": "find names used too early inside same-file templates",
    "const-order": "find file-scope constants initialized before their dependencies",
    "redeclared": "find duplicate file-scope and namespace declarations and definitions",
    "stmt": "find statements missing a terminating semicolon and unsupported u/U/u8 literal prefixes",
    "switch": "find duplicate case and default labels in one switch",
    "arity": "find free-function and known method calls with an impossible argument count",
    "member": "find missing or ambiguous members and calls to scalar fields on a known struct or class",
    "type-literal": "find string and numeric literals used with incompatible types",
    "type-order": "find types used above their same-file declarations",
    "delegate-ref": "find unsafe floating-point reference parameters in delegates",
    "tuple-param": "find unsafe string or reference parameters in tuple-returning functions",
    "scope": "find same-scope redeclarations and locals used before their declaration or after their block",
    "return": "find incompatible returns and proven non-void fallthrough, through loops and switches",
    "call-type": "find calls whose known argument types match no overload",
    "intrinsics": "find evidence-backed invalid intrinsic call shapes",
    "api-arity": "find host API calls with an undocumented argument count",
}

_DEEP_RULE_DESCRIPTIONS = {
    "inference": "check inferred types for incompatible uses",
    "template": "check supported template instantiations",
    "overload": "check calls against known overloads",
}
_CLI_RULES = (*RULES, *_DEEP_RULE_DESCRIPTIONS)
_ANALYSIS_COUNTS = ("inferred", "instantiated", "resolved", "unresolved")
_ANALYSIS_NOTICE = "Unresolved cases are unknown; a clean result does not certify compilation or runtime success."
_CLOSURE_RULES = frozenset(("pragma", "cycle"))
_ADVISORY_RULES = frozenset(("pragma", "const-order", "delegate-ref", "tuple-param"))
_AUTO_ADVISORY_RULES = _ADVISORY_RULES.union(("undeclared",), _DEEP_RULE_DESCRIPTIONS)
_DIRECT_RULES = frozenset(("cycle", "balance", "separator", "redeclared", "stmt", "switch", "arity", "type-literal",
                           "intrinsics", "api-arity"))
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
        allow_abbrev=False, add_help=False,
        formatter_class=lambda prog: argparse.RawDescriptionHelpFormatter(prog, width=88),
        usage=("%(prog)s [OPTIONS] [ENTRY.em | --bundle FILE | -]\n"
               "       %(prog)s --list-rules [--json] | --list-api [--json]\n"
               "       %(prog)s --version [--json] | --self-test"),
        description="Offline EnmaScript checks. Semantic checks run automatically as warnings.",
        epilog=("Examples:\n"
                "  python %(prog)s main.em\n"
                "  python %(prog)s --deep --json main.em\n\n"
                "Exit: 0 no blocking findings, 1 blocking findings, 2 invalid or incomplete.\n"
                "Warnings never block. Possible imports always warn."),
    )
    parser.color = False
    common = parser.add_argument_group("common")
    common.add_argument("entry", nargs="?", metavar="ENTRY.em",
                        help="entry file (default: ./main.em), or - for UTF-8 stdin")
    common.add_argument("--deep", action="store_true",
                        help="treat inference, template, overload and undeclared findings as errors "
                             "(except possible imports); show severity and confidence")
    common.add_argument("--json", action="store_true", help="write one JSON result with diagnostics to stdout")
    common.add_argument("--quiet", action="store_true", help="hide all text summaries, keep findings and warnings")
    common.add_argument("--d", dest="deep", action="store_true", help=argparse.SUPPRESS)
    common.add_argument("--diagnostics", action="store_true", help=argparse.SUPPRESS)

    inputs = parser.add_argument_group("input")
    inputs.add_argument("--bundle", metavar="FILE", help="check a flattened bundle")
    inputs.add_argument("--root", metavar="DIR", help="fallback include root for disk entries")
    inputs.add_argument("-D", dest="defines", action="append", default=[], metavar="NAME[=VALUE]",
                        help="define a macro (repeatable)")
    inputs.add_argument("-E", "--expand", action="store_true", help="preprocess only, with #line markers (accepts -D)")

    selection = parser.add_argument_group("rule selection")
    selection.add_argument("--rules", metavar="LIST", help="run only comma-separated rules; semantic rules imply --deep")
    selection.add_argument("--skip", metavar="LIST", help="skip comma-separated rules")
    selection.add_argument("--allow", action="append", default=[], metavar="NAME",
                           help="allow a bare host symbol (repeatable)")

    info = parser.add_argument_group("info")
    info.add_argument("--list-rules", action="store_true", help="list rules and descriptions")
    info.add_argument("--list-api", action="store_true", help="list documented API arity checks (partial coverage)")
    info.add_argument("--version", action="store_true", help="show the linter version")
    info.add_argument("--self-test", action="store_true", help="run built-in smoke tests")
    info.add_argument("-h", "--help", action="help", help="show this help message and exit")
    return parser


def _elapsed_ms(start):
    return (time.perf_counter() - start) * 1000.0


def _write_json(payload, diagnostics=(), *, indent=None):
    payload.update(schema=1, diagnostics=diagnostics)
    sys.stdout.write(json.dumps(payload, indent=indent, ensure_ascii=True) + "\n")


def _write_lint_json(findings, rules, unit, ms, status, problems=(), skipped=(), *,
                     analysis=None, warnings=(), diagnostics=()):
    payload = result_payload(findings, rules, unit, ms, status, problems, skipped)
    payload.update(analysis=analysis, warnings=warnings)
    _write_json(payload, diagnostics, indent=2)


def _incomplete(message, start, json_mode=False, rules=(), unit=None, skipped=()):
    if json_mode:
        _write_lint_json([], rules, unit, _elapsed_ms(start), "incomplete", (str(message),), skipped)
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


def _list_rules(json_mode):
    problem = _rule_metadata_problem()
    if problem:
        _human_print(f"error: internal rule metadata mismatch: {problem}", file=sys.stderr)
        return 2
    descriptions = _RULE_DESCRIPTIONS | _DEEP_RULE_DESCRIPTIONS
    if json_mode:
        rules = [dict(name=name, description=descriptions[name],
                      default_severity="advisory" if name in _AUTO_ADVISORY_RULES else "error",
                      deep_severity="advisory" if name in _ADVISORY_RULES else "error",
                      default=True, deep_only=False, stdin_bundle=name not in _CLOSURE_RULES)
                 for name in _CLI_RULES]
        _write_json({"rules": rules}, indent=2)
        return 0
    width = max(map(len, _CLI_RULES))
    for name in _CLI_RULES:
        label = "(advisory) " if name in _AUTO_ADVISORY_RULES else ""
        _human_print(f"{name:<{width}}  {label}{descriptions[name]}")
    return 0


def _api_listing_arities(catalog):
    return {
        name: sorted(catalog[name], key=lambda pair: (pair[0], pair[1] is None, pair[1]))
        for name in sorted(catalog)
    }


def _list_api(json_mode, start):
    try:
        free = _api_load_arities()
        members, _ = _api_load_members()
    except (ValueError, RuntimeError):
        return _incomplete("cannot load API arity catalogs", start, json_mode)

    def source_counts(functions, methods):
        # A name in both sources counts once in the merged totals.
        return {"free": len(free.keys() & functions.keys()), "members": len(members.keys() & methods.keys())}

    payload = {
        "notice": ("Documented API arity checks only; coverage is not exhaustive. "
                   "Member checks require a known receiver."),
        "totals": {"free": len(free), "members": len(members)},
        "by_source": {
            "enma": source_counts(_ENMA_API_ARITIES, _ENMA_API_MEMBER_ARITIES),
            "perception": source_counts(_PERCEPTION_API_ARITIES, _PERCEPTION_API_MEMBER_ARITIES),
        },
        "free": _api_listing_arities(free),
        "members": _api_listing_arities(members),
    }
    if json_mode:
        _write_json(payload)
        return 0
    _human_print(payload["notice"])
    counts = payload["by_source"]
    for key, label in (("free", "Free functions"), ("members", "Members")):
        _human_print(f"{label}: {payload['totals'][key]} "
                     f"(Enma: {counts['enma'][key]}, Perception: {counts['perception'][key]})")
        for name, ranges in payload[key].items():
            _human_print(f"  {name}: " + ", ".join(_api_render_range(lo, hi) for lo, hi in ranges))
    return 0


def _cli_rules(raw, option, default=()):
    # The library parser deliberately accepts only the original RULES.
    if raw is None:
        return list(default)
    parts = [name.strip() for name in raw.split(",")]
    if not all(parts):
        raise ValueError(f"{option} must name at least one rule and may not contain an empty item")
    unknown = [name for name in parts if name not in _CLI_RULES]
    if unknown:
        raise ValueError(f"unknown rule(s): {' '.join(unknown)} in {option}; known: {' '.join(_CLI_RULES)}")
    return list(dict.fromkeys(parts))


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

    deep_tests = (
        (
            "mapped macro expansion",
            '#define PAIR 1 2\n#line 41 "expanded.em"\nconst int32 VALUES[] = {PAIR};\n',
            ("separator",),
            ("separator", "expanded.em", 41),
        ),
        (
            "template call and local inference",
            "template<typename T> T smoke_identity(T value) { return value; }\n"
            "void smoke() { auto result = smoke_identity(42); }\n",
            tuple(_DEEP_RULE_DESCRIPTIONS),
            None,
        ),
    )
    failed = 0
    total = len(tests) + len(deep_tests)
    for index, (name, source, rules, expected) in enumerate(tests + deep_tests, 1):
        try:
            deep = index > len(tests)
            unit, state = build(entry=f"<self-test-{index}>", text=source, deep=deep)
            if deep:
                findings, report = _deep_check(unit, state, rules)
                if report["performed"] and not all(report[k] for k in ("inferred", "instantiated", "resolved")):
                    raise RuntimeError(f"missing semantic results: {report}")
            else:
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
        _human_print(f"self-test: {failed} of {total} failed", file=sys.stderr)
        return 1
    _human_print(f"self-test: {total} passed")
    return 0


def _mode_problem(args):
    modes = int(args.entry is not None) + int(args.bundle is not None) + int(args.self_test) + int(args.list_rules)
    if args.version and (modes or args.list_api):
        return "use --version alone or with --json"
    if args.list_api and modes:
        return "--list-api cannot be combined with ENTRY.em, --bundle, -, --self-test, or --list-rules"
    if modes == 0 and not (args.list_api or args.version):
        return "choose one input: ENTRY.em, --bundle FILE, -, --self-test, or --list-rules"
    if modes > 1:
        return "choose exactly one of ENTRY.em, --bundle FILE, -, --self-test, or --list-rules"
    info = args.self_test or args.list_rules or args.list_api or args.version
    if info or args.expand:
        extras = []
        if info and args.root is not None:
            extras.append("--root")
        if info and args.defines:
            extras.append("-D")
        if info and args.expand:
            extras.append("--expand")
        if args.deep:
            extras.append("--deep")
        if args.allow:
            extras.append("--allow")
        if args.rules is not None:
            extras.append("--rules")
        if args.skip is not None:
            extras.append("--skip")
        if args.quiet:
            extras.append("--quiet")
        if args.diagnostics:
            extras.append("--diagnostics")
        if args.json and not (args.list_rules or args.list_api or args.version):
            extras.append("--json")
        if extras:
            if args.version:
                return f"--version cannot be combined with {', '.join(extras)}"
            if args.list_api:
                return f"--list-api cannot be combined with {', '.join(extras)}"
            if not info:
                return f"-E/--expand cannot be combined with {', '.join(extras)}"
            return f"{', '.join(extras)} may only be used for a lint input"
    return ""


_CLI_IMPORT_TOKEN = re.compile(
    r"\b(?:import\s+(?:[\w.:]+|<[^;{}<>]+>)|using\s+(?P<wildcard>namespace\s+)?"
    r"(?P<path>(?:::)?(?:[A-Za-z_]\w*\s*::\s*)*[A-Za-z_]\w*))\s*;"
    r"|[{}]|[A-Za-z_]\w*"
)


def _cli_imported(unit, misses):
    """Find bare-use offsets whose lookup reaches an unindexed import."""
    if not misses or ("import" not in unit.text and "using" not in unit.text):
        return set()
    sites = {start for f in misses for start in f.offsets}
    local = {tuple(IDENT.findall(m[1])) for m in _api_NAMESPACE_DEF.finditer(unit.text)}
    imported, active, scopes = set(), set(), [set()]

    def mark(start):
        if start in sites:
            imported.add(start)

    for token in _CLI_IMPORT_TOKEN.finditer(unit.text):
        word = token[0]
        if word == "{":
            scopes.append(set())
        elif word == "}":
            if len(scopes) > 1:
                active.difference_update(scopes.pop())
        elif word.endswith(";"):
            name = "*"
            if token["path"]:
                parts = tuple(IDENT.findall(token["path"]))
                if not token["wildcard"]:
                    parts, name = parts[:-1], parts[-1]
                if not parts or parts in local:
                    continue
            # An uppercase package name may itself have triggered the symbol check.
            for part in IDENT.finditer(word):
                mark(token.start() + part.start())
            if name not in active:
                active.add(name)
                scopes[-1].add(name)
        elif "*" in active or word in active:
            mark(token.start())
    return imported


def _cli_diagnostics(unit, findings, strict, *, records=None):
    advisory_rules = _ADVISORY_RULES if strict else _AUTO_ADVISORY_RULES
    uncertain = _cli_imported(unit, [f for f in findings if f.rule == "undeclared"]) if strict else set()
    blocking, warnings = [], []
    for finding in findings:
        levels = (finding.advisory or finding.rule in advisory_rules,)
        if uncertain and finding.rule == "undeclared":
            levels = sorted({finding.advisory or start in uncertain for start in finding.offsets})
        for advisory in levels:
            if advisory:
                warnings.append(str(finding))
            else:
                blocking.append(finding)
            if records is not None:
                confidence = "high" if finding.rule in _DIRECT_RULES else "medium"
                records.append(dict(finding.as_dict(), severity="warning" if advisory else "error",
                                    confidence="low" if advisory else confidence))
    return blocking, warnings


def _cli_warning_record(message, rule):
    file = line = None
    if rule == "preprocessor":
        # Both #line filenames and warning bodies can contain a second :N: marker.
        parts = re.split(r":([1-9][0-9]{0,9}): ", message, maxsplit=2)
        if len(parts) == 3 and parts[0]:
            file, line, message = parts[0], int(parts[1]), parts[2]
    return dict(severity="warning", confidence="low", rule=rule, file=file, line=line, message=message)


def _emit_diagnostic(row):
    site = "" if row["file"] is None else f"{row['file']}:{row['line']}: "
    label = f"{row['severity']} [{row['confidence']} confidence]"
    target = sys.stderr if row["severity"] == "warning" else sys.stdout
    _human_print(f"{site}{label}: {row['rule']}: {row['message']}", file=target)
    if row.get("hint"):
        _human_print(f"  hint: {row['hint']}", file=target)


def _emit_warnings(warnings):
    for warning in warnings:
        _human_print(f"warning: {warning}", file=sys.stderr)


def _expand_source(source, defines):
    warnings = []
    try:
        raw, _, _ = _pp_source(**source, defines=defines, warnings=warnings)
    finally:
        _emit_warnings(warnings)
    stream = getattr(sys.stdout, "buffer", None)
    try:
        if stream is None:
            sys.stdout.write(raw)
        else:
            sys.stdout.flush()
            stream.write(raw.encode("utf-8"))
            stream.flush()
    except (OSError, UnicodeError) as error:
        raise LintInputError("<stdout>", f"cannot write expanded source: {error}") from None


def _deep_check(unit, state, rules):
    regular = [name for name in rules if name in RULES]
    findings = check(unit, state, regular) if regular else []
    if any(name in _DEEP_RULE_DESCRIPTIONS for name in rules):
        extra, report = deep_analyze(unit, dict(state, deep_existing=findings))
        if not isinstance(report, dict) or any(
                type(report.get(key)) is not int or report[key] < 0 for key in _ANALYSIS_COUNTS):
            raise RuntimeError("invalid semantic analysis counts")
        # `inference` named an unknown return value first (0.2.0); the advisory `undeclared` copy is dropped.
        inferred = {(f.file, f.line, f.message.split('`')[1]) for f in extra
                    if f.rule == 'inference' and f.message.startswith('undeclared identifier `')}
        findings = [*(f for f in findings if not f.unknown_value or (f.file, f.line, f.unknown_value) not in inferred),
                    *extra]
        analysis = dict(report, performed=True, notice=_ANALYSIS_NOTICE)
    else:
        analysis = dict.fromkeys(_ANALYSIS_COUNTS, 0)
        analysis.update(performed=False, notice=_ANALYSIS_NOTICE)
    # Keep mapped locations and different messages or rules at the same location.
    unique = {(f.file, f.line, f.rule, f.message): f for f in findings if f.rule in rules}
    return [unique[key] for key in sorted(unique)], analysis


def _emit_lint(args, findings, rules, unit, state, start, status, problems=(), skipped=(), analysis=None,
               *, advisories=(), diagnostics=None):
    ms = _elapsed_ms(start)
    warnings = []
    for key, rule in (("pp_warnings", "preprocessor"), ("warnings", "warning")):
        for warning in state.get(key, ()):
            message = str(warning)
            warnings.append(message)
            if diagnostics is not None:
                diagnostics.append(_cli_warning_record(message, rule))
    warnings.extend(advisories)
    if diagnostics is not None:
        diagnostics.sort(key=lambda r: (r["file"] is None, r["file"], r["line"], r["rule"], r["message"]))
    if args.json:
        _write_lint_json(findings, rules, unit, ms, status, problems, skipped,
                         analysis=analysis, warnings=warnings, diagnostics=diagnostics)
        return

    if diagnostics is not None:
        for row in diagnostics:
            _emit_diagnostic(row)
    else:
        _emit_warnings(warnings)
        for finding in findings:
            _human_print(finding)
            if finding.hint:
                _human_print(f"  hint: {finding.hint}")
    for problem in problems:
        _human_print(f"error: incomplete check: {problem}", file=sys.stderr)
    if problems or args.quiet:
        return

    files = len(unit.files) if unit else 0
    lines = len(unit.lines) if unit else 0
    summary = (f"{len(findings)} finding(s)" if diagnostics is None else
               f"{len(findings)} error(s), {len(warnings)} warning(s)")
    _human_print(f"{summary} in {files} file(s), {lines} lines ({ms:.0f} ms)")
    _human_print(f"  status: {status}; rules: {' '.join(rules)}")
    if args.deep and analysis is not None:
        counts = ", ".join(f"{key}: {analysis[key]}" for key in _ANALYSIS_COUNTS)
        detail = counts if analysis["performed"] else "skipped (no semantic rules selected)"
        _human_print(f"  analysis: {detail}")
        _human_print(f"  {_ANALYSIS_NOTICE}")
    if skipped:
        _human_print(f"  skipped for this input: {' '.join(skipped)}")
    allowed = len(args.allow)
    if allowed:
        _human_print(f"  additional host symbols: {allowed}")


def main(argv=None):
    try:
        return _main(argv)
    finally:
        _TEXT_INDEXES.clear()  # the indexes hold the unit's texts; an embedding caller keeps running


def _main(argv=None):
    start = time.perf_counter()
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    json_requested = "--json" in raw_argv
    try:
        args = _parser().parse_args(raw_argv)
    except _CliUsageError as error:
        return _incomplete(f"{error}; use --help for usage", start, json_requested)

    rules, skipped = [], []

    def incomplete(message):
        return _incomplete(message, start, args.json, rules, skipped=skipped)

    info = args.list_rules or args.list_api or args.version or args.self_test
    if not info and args.entry is None and args.bundle is None:
        try:
            if Path("main.em").is_file():
                args.entry = "main.em"
        except OSError as error:
            return incomplete(f"cannot inspect main.em: {error}")
    problem = _mode_problem(args)
    if problem:
        return incomplete(problem)
    if args.version:
        if args.json:
            _write_json({"version": __version__})
        else:
            print(f"em_lint {__version__}")
        return 0
    if args.self_test:
        return _self_test()
    if args.list_rules:
        return _list_rules(args.json)
    if args.list_api:
        return _list_api(args.json, start)

    for define in args.defines:
        if not _BARE_NAME.fullmatch(define.partition("=")[0]) or any(c in define for c in "\r\n\0"):
            return incomplete(f"-D expects NAME[=VALUE] with a bare ASCII name and one line; invalid: {define!r}")

    try:
        selected = [] if args.expand else _cli_rules(args.rules, "--rules", _CLI_RULES)
        if args.rules is not None and any(name in _DEEP_RULE_DESCRIPTIONS for name in selected):
            args.deep = True
        dropped = _cli_rules(args.skip, "--skip")
        rules = selected
    except ValueError as error:
        return incomplete(error)

    invalid_allow = [name for name in args.allow if not _BARE_NAME.fullmatch(name)]
    if invalid_allow:
        shown = ", ".join(repr(name) for name in invalid_allow)
        return incomplete(f"--allow expects one bare ASCII symbol per option; invalid: {shown}")
    args.allow = list(dict.fromkeys(args.allow))

    stdin_mode = args.entry == "-"
    disk_entry = args.entry is not None and not stdin_mode
    if args.bundle == "-":
        return incomplete("--bundle - is not supported; use positional - to lint UTF-8 stdin")
    if args.root is not None and not disk_entry:
        return incomplete("--root is only valid with a disk ENTRY.em")
    if disk_entry and Path(args.entry).suffix.lower() != ".em":
        return incomplete(f"entry must be an .em file: {args.entry}")

    skipped = [name for name in rules if name in dropped]
    rules = [name for name in rules if name not in dropped]
    if args.bundle is not None or stdin_mode:
        unavailable = [name for name in rules if name in _CLOSURE_RULES]
        rules = [name for name in rules if name not in _CLOSURE_RULES]
        skipped.extend(unavailable)
    if not rules and not args.expand:
        return incomplete("no effective rules remain after --skip and input-specific filtering")

    root = None
    if args.root is not None:
        root = Path(args.root)
        try:
            if not root.exists():
                return incomplete(f"include root does not exist: {root}")
            if not root.is_dir():
                return incomplete(f"include root is not a directory: {root}")
        except OSError as error:
            reason = getattr(error, "strerror", None) or str(error)
            return incomplete(f"cannot inspect include root {root}: {reason}")

    try:
        if stdin_mode:
            source = dict(entry="<stdin>", text=_read_stdin())
        elif args.bundle is not None:
            source = dict(bundle=args.bundle)
        elif root is not None:
            entry = Path(args.entry)
            if not entry.is_absolute() and not entry.exists():
                fallback = root / entry
                if fallback.exists():
                    entry = fallback
            source = dict(entry=entry, root=root)
        else:
            source = dict(entry=args.entry)
        if args.expand:
            _expand_source(source, args.defines)
            return 0
        unit, state = build(**source, deep=args.deep, defines=args.defines)
    except (LintInputError, StripError) as error:
        return incomplete(error)
    except RecursionError:
        return incomplete("input nesting is too deep to analyze safely")
    except ValueError as error:
        return incomplete(f"invalid source metadata: {error}")
    except (RuntimeError, OverflowError) as error:
        return incomplete(f"cannot prepare source: {error}")
    except (OSError, UnicodeError) as error:
        path = getattr(error, "filename", None) or args.bundle or args.entry or "<stdin>"
        reason = getattr(error, "strerror", None) or str(error)
        return incomplete(f"{path}: cannot read input: {reason}")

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
    state["allowed"] = set(args.allow)
    need_api = [name for name in rules if name in _API_RULES]
    if need_api and not api_available:
        problems.append("host symbol inventory is empty; required by: " + " ".join(need_api))

    findings, advisories, analysis = [], [], None
    diagnostics = [] if args.json or args.deep or args.diagnostics else None
    if not problems:
        try:
            findings, analysis = _deep_check(unit, state, rules)
            analysis["mode"] = "deep" if args.deep else "auto"
            strict = args.deep or args.rules is not None
            findings, advisories = _cli_diagnostics(unit, findings, strict, records=diagnostics)
        except (LintInputError, StripError) as error:
            problems.append(str(error))
        except RecursionError:
            problems.append("input nesting is too deep to analyze safely")
        except ValueError as error:
            problems.append(f"invalid source metadata: {error}")
        except (RuntimeError, OverflowError) as error:
            problems.append(f"cannot complete check: {error}")
        except (OSError, UnicodeError) as error:
            reason = getattr(error, "strerror", None) or str(error)
            problems.append(f"cannot complete check: {reason}")

    status = "incomplete" if problems else "findings" if findings else "complete"
    _emit_lint(args, findings, rules, unit, state, start, status, problems, skipped, analysis,
               advisories=advisories, diagnostics=diagnostics)
    if problems:
        return 2
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
