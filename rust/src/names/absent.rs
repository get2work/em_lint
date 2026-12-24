pub(super) const ABSENT: &[(&str, &str, &[&str])] = &[
    ("array", "difference_type", &[]),
    ("array", "pointer", &[]),
    ("hash", "argument_type", &[]),
    ("hash", "result_type", &[]),
    ("initializer_list", "const_iterator", &[]),
    ("initializer_list", "iterator", &[]),
    ("initializer_list", "reference", &[]),
    ("initializer_list", "size_type", &[]),
    ("initializer_list", "value_type", &[]),
    ("map", "const_reference", &[]),
    ("map", "difference_type", &[]),
    ("map", "key_compare", &[]),
    ("map", "node_type", &[]),
    ("map", "pointer", &[]),
    ("map", "reference", &[]),
    ("map", "reverse_iterator", &[]),
    (
        "numeric_limits",
        "denorm_min()",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    ("numeric_limits", "digits", &["float32", "float64"]),
    (
        "numeric_limits",
        "digits10",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "epsilon()",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "has_infinity",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "has_quiet_NaN",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "inf()",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "infinity()",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "is_bounded",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "is_exact",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "is_iec559",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "is_integer",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "is_modulo",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    ("numeric_limits", "is_signed", &["float32", "float64"]),
    ("numeric_limits", "lowest()", &["float32", "float64"]),
    ("numeric_limits", "max()", &["float32", "float64"]),
    (
        "numeric_limits",
        "max_digits10",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "max_exponent",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "max_exponent10",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "max_value()",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    ("numeric_limits", "min()", &["float32", "float64"]),
    (
        "numeric_limits",
        "min_exponent",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "min_value()",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "nan()",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "quiet_NaN()",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "radix",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "round_error()",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "signaling_NaN()",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    (
        "numeric_limits",
        "size",
        &[
            "bool", "char", "float32", "float64", "int16", "int32", "int64", "int8", "uint16", "uint32", "uint64",
            "uint8",
        ],
    ),
    ("optional", "iterator", &[]),
    ("optional", "value_type", &[]),
    ("pair", "first_type", &[]),
    ("pair", "second_type", &[]),
    ("queue", "container_type", &[]),
    ("queue", "reference", &[]),
    ("queue", "size_type", &[]),
    ("queue", "value_type", &[]),
    ("set", "key_compare", &[]),
    ("set", "node_type", &[]),
    ("set", "reverse_iterator", &[]),
    ("set", "value_compare", &[]),
    ("stack", "container_type", &[]),
    ("stack", "reference", &[]),
    ("stack", "size_type", &[]),
    ("stack", "value_type", &[]),
    ("string", "allocator_type", &[]),
    ("string", "difference_type", &[]),
    ("string", "format()", &[]),
    ("string", "from_int()", &[]),
    ("string", "from_utf8()", &[]),
    ("string", "join()", &[]),
    ("string", "pointer", &[]),
    ("string", "reverse_iterator", &[]),
    ("string", "traits_type", &[]),
    ("string_view", "traits_type", &[]),
    ("unique_ptr", "deleter_type", &[]),
    ("unique_ptr", "element_type", &[]),
    ("unique_ptr", "pointer", &[]),
    ("unordered_map", "hasher", &[]),
    ("unordered_map", "key_equal", &[]),
    ("unordered_map", "local_iterator", &[]),
    ("unordered_map", "node_type", &[]),
    ("unordered_set", "hasher", &[]),
    ("vector", "allocator_type", &[]),
    ("vector", "const_pointer", &[]),
    ("vector", "const_reverse_iterator", &[]),
    ("vector", "pointer", &[]),
    ("vector", "reverse_iterator", &[]),
];
