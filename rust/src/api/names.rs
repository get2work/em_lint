use super::table::{function, host_type, is_host_name};

#[rustfmt::skip]
const UNCATALOGUED: &[&str] = &[
    "__asm_mfence", "__asm_nop", "__asm_pause", "__asm_rdtsc", "__b64_char", "__b64_val", "__big_int_digits",
    "__bn_add_one", "__bn_cmp", "__bn_mul_pow10", "__bn_mul_small", "__bn_shl", "__bn_shr_round", "__bn_sub_in",
    "__bn_sum", "__bn_to_dec", "__digits_to_str", "__float_fixed_digits", "__func__", "__has_avx128",
    "__has_avx256", "__has_avx512", "__hex_char", "__hex_nib", "__hex_upper", "__json_append", "__json_escape",
    "__json_hex_digit", "__json_indent_to", "__json_num_str", "__json_write_str", "__m128", "__m128_load",
    "__m128_store", "__m128d", "__m128d_load", "__m128d_store", "__m128i", "__m128i_load", "__m128i_store",
    "__m256", "__m256_load", "__m256_store", "__m256d", "__m256d_load", "__m256d_store", "__m256i", "__m256i_load",
    "__m256i_store", "__m512", "__m512_load", "__m512_store", "__m512d", "__m512d_load", "__m512d_store", "__m512i",
    "__m512i_load", "__m512i_store", "__net_adopt_bytes", "__net_join_headers", "__net_take_message",
    "__net_take_response", "__perc_arr_u32_at", "__proc_adopt_u64s", "__reflect_count", "__reflect_name",
    "__reflect_offset", "__reflect_type", "__simd_min2", "__simd_min3", "__simd_v3_add", "__simd_v3_cross",
    "__simd_v3_dot", "__simd_v3_mul", "__simd_v3_neg", "__simd_v3_scale", "__simd_v3_sub", "__simd_v4_add",
    "__simd_v4_cross", "__simd_v4_dot", "__simd_v4_mul", "__simd_v4_neg", "__simd_v4_scale", "__simd_v4_sub",
    "__std_memcpy", "__std_memmove", "__std_memset", "__time_raise", "__to_string_fixed6", "__uc_adopt_bytes",
    "__va_count", "__win_adopt_bytes", "__winfo_adopt", "__zydis_adopt_bytes", "confine_cursor", "disable_cursor",
    "double", "float", "int", "int16_t", "int32_t", "int64_t", "int8_t", "intptr_t", "load_sound_mem", "nullptr_t",
    "ptrdiff_t", "simd_memcpy", "simd_memset", "size_t", "typeid", "uint16_t", "uint32_t", "uint64_t", "uint8_t",
    "uintptr_t", "wchar_t",
];

// `s.step(1)` compiles for any struct, `s.clamp(1, 2)` does not: only functions written in Enma are found this way.
#[rustfmt::skip]
const FOUND_AS_METHODS: &[&str] = &[
    "add_days", "add_seconds", "align_down", "align_up", "approx_eq", "base64_decode", "base64_encode",
    "bit_reverse", "bit_reverse_i32", "bool_to_str", "bswap", "bswap_i32", "char_to_str", "chr", "clear_bit", "clz",
    "clz_i32", "cpu_brand", "cpu_has", "cpu_vendor", "ctz", "ctz_i32", "days_in_month", "deg_to_rad", "diff_ms",
    "diff_s", "diff_us", "ease_in", "ease_in_out", "ease_out", "extract_bits", "float_to_str", "fract", "from_ymd",
    "from_ymdhms", "hex_decode", "hex_to_int", "insert_bits", "int_to_str", "inverse_lerp", "is_finite", "is_inf",
    "is_nan", "is_pow2", "iso_format", "iso_format_local", "json_array", "json_object", "json_parse", "lerp_angle",
    "local_now_us", "locale_name", "log_base", "mat4_from_quat", "mat4_identity", "mat4_look_at",
    "mat4_orthographic", "mat4_perspective", "mat4_rotation_axis", "mat4_rotation_x", "mat4_rotation_y",
    "mat4_rotation_z", "mat4_scale", "mat4_translation", "memcmp", "memcpy", "memmove", "memory_barrier", "memset",
    "move_toward", "next_pow2", "ord", "parity", "parity_i32", "popcount", "popcount_i32", "prev_pow2",
    "quat_from_axis_angle", "quat_from_euler", "quat_identity", "rad_to_deg", "rand_int", "read_barrier", "remap",
    "rotl", "rotl_i32", "rotr", "rotr_i32", "saturate", "set_bit", "sign", "simd_abs_f32", "simd_abs_f64",
    "simd_add_f32", "simd_add_f64", "simd_add_i16", "simd_add_i32", "simd_add_i64", "simd_add_i8", "simd_and",
    "simd_cmp_eq_f64", "simd_cmp_eq_i8", "simd_cmp_lt_f64", "simd_div_f32", "simd_div_f64", "simd_dot_f32",
    "simd_dot_f64", "simd_fma_f64", "simd_max_f32", "simd_max_f64", "simd_max_reduce_f64", "simd_memcpy",
    "simd_memset", "simd_min_f32", "simd_min_f64", "simd_min_reduce_f64", "simd_movemask_i8", "simd_mul_f32",
    "simd_mul_f64", "simd_mul_i16", "simd_mul_i32", "simd_mul_i64", "simd_or", "simd_scale_f64", "simd_shuffle_i8",
    "simd_sqrt_f32", "simd_sqrt_f64", "simd_sub_f32", "simd_sub_f64", "simd_sub_i16", "simd_sub_i32",
    "simd_sub_i64", "simd_sub_i8", "simd_sum_f32", "simd_sum_f64", "simd_sum_i64", "simd_xor", "smoothstep", "step",
    "test_bit", "timezone_name", "toggle_bit", "url_decode", "url_encode", "windows_version_string", "wrap",
    "write_barrier", "wstring_from_str", "wstring_from_utf8_ptr", "wstring_from_wchar_ptr", "wstring_to_str",
];

pub fn found_as_method(name: &str) -> bool {
    FOUND_AS_METHODS.binary_search(&name).is_ok()
}

#[rustfmt::skip]
const HOST_ENUMERATORS: &[&str] = &[
    "above_normal", "accent", "all", "always_on", "below_normal", "bg", "border", "bottom", "center", "char_input",
    "clicked", "code", "cs", "destroyed", "disabled", "double_clicked", "ds", "editor_auto_pair",
    "editor_caret_moved", "editor_edit_applied", "editor_gutter_clicked", "editor_indent", "editor_is_word_char",
    "editor_key_pre", "editor_paste", "editor_scroll_changed", "editor_sel_changed", "editor_tab", "eflags",
    "element_button_bg", "element_button_bg_hover", "element_button_text", "element_group_bg",
    "element_group_border", "element_label", "element_row_hover", "element_separator", "element_slider_fill",
    "element_slider_thumb", "element_slider_track", "element_toggle_knob", "element_toggle_off",
    "element_toggle_on", "element_value_text", "error", "es", "exec", "far", "focus_gained", "focus_lost",
    "frame_bg", "frame_border", "frame_border_thickness", "frame_chrome_bg", "frame_focus_gained",
    "frame_focus_lost", "frame_rounding", "frame_title", "fs", "fs_base", "gs", "gs_base", "highest", "horizontal",
    "hover", "hovered", "info", "item_activated", "key_down", "key_up", "layout_top_offset", "left", "legacy_16",
    "legacy_32", "long_64", "long_compat_16", "long_compat_32", "lowest", "mem_unmapped", "mouse_enter",
    "mouse_leave", "mxcsr", "near", "none", "normal", "off", "on", "position", "position_base", "position_unscaled",
    "post_execute", "pre_execute", "pressed", "r10", "r11", "r12", "r13", "r14", "r15", "r8", "r9", "rax", "rbp",
    "rbx", "rcx", "rdi", "rdx", "read", "real_16", "released", "right", "right_clicked", "rip", "rsi", "rsp", "rw",
    "rwx", "rx", "scroll", "scroll_x", "scroll_y", "short_", "should_render", "sidebar_bg", "sidebar_item_active",
    "sidebar_item_hover", "sidebar_scrollbar", "sidebar_separator", "sidebar_text", "sidebar_text_selected",
    "single", "size", "size_unscaled", "ss", "success", "text", "text_dim", "toggle", "tooltip_hide",
    "tooltip_show", "top", "value_changed", "vertical", "w16", "w32", "w64", "w8", "warning", "widget_execute",
    "width_none", "write", "xmm0", "xmm1", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15", "xmm2", "xmm3",
    "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "ymm0", "ymm1", "ymm10", "ymm11", "ymm12", "ymm13", "ymm14",
    "ymm15", "ymm2", "ymm3", "ymm4", "ymm5", "ymm6", "ymm7", "ymm8", "ymm9",
];

#[rustfmt::skip]
const KEY_NAMES: &[&str] = &[
    "a", "add", "alt", "b", "backspace", "c", "caps_lock", "ctrl", "d", "decimal", "delete_", "divide", "down", "e",
    "end", "enter", "escape", "f", "f1", "f10", "f11", "f12", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "g",
    "h", "home", "i", "insert", "j", "k", "k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7", "k8", "k9", "l", "lalt",
    "lbutton", "lctrl", "left", "lshift", "lwin", "m", "mbutton", "multiply", "n", "num_lock", "numpad0", "numpad1",
    "numpad2", "numpad3", "numpad4", "numpad5", "numpad6", "numpad7", "numpad8", "numpad9", "o", "p", "page_down",
    "page_up", "pause", "q", "r", "ralt", "rbutton", "rctrl", "right", "rshift", "rwin", "s", "scroll_lock",
    "shift", "space", "subtract", "t", "tab", "u", "up", "v", "w", "x", "xbutton1", "xbutton2", "y", "z",
];

pub fn is_host_enumerator(name: &str) -> bool {
    HOST_ENUMERATORS.binary_search(&name).is_ok()
}

// Found without `vk::` too, but refused as "not visible here" wherever the compiler checks the use.
pub fn is_key_name(name: &str) -> bool {
    KEY_NAMES.binary_search(&name).is_ok()
}

pub fn is_global_name(name: &str) -> bool {
    is_host_name(name)
        || function(name).is_some()
        || host_type(name).is_some()
        || UNCATALOGUED.binary_search(&name).is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn global_names() {
        assert!(UNCATALOGUED.is_sorted_by(|a, b| a < b));
        assert!(FOUND_AS_METHODS.is_sorted_by(|a, b| a < b));
        assert!(KEY_NAMES.is_sorted_by(|a, b| a < b) && is_key_name("z"));
        assert!(HOST_ENUMERATORS.is_sorted_by(|a, b| a < b));
        assert!(is_host_enumerator("none") && !is_host_enumerator("z"));
        assert!(found_as_method("step") && found_as_method("sign") && !found_as_method("clamp"));
        for name in
            ["mat4", "button_t", "json_value", "__m128i", "__asm_pause", "disable_cursor", "simd_memcpy", "typeid"]
        {
            assert!(is_global_name(name), "{name}");
        }
        assert!(!is_global_name("mat5") && !is_global_name("vector") && !is_global_name("std"));
    }
}
