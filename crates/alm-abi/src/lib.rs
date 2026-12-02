//! The `alm` ABI SSOT: the one zero-dependency contract the compiler
//! (`alm`), the runtime (`alm-rt`) and the host driver (`alm-driver`)
//! all consume. Everything here is the compile-time law the three
//! parties share — element kinds, the packed `Any` cell, string keys,
//! the 56-byte `AlmTable` header layout, the table `flags` byte, and
//! the C-ABI function-pointer typedefs the host resolves by `dlsym`.

use std::collections::HashMap;

// ---------------------------------------------------------------------------
// Boundary element kinds — mirror `lib.rs`, verbatim.

/// The boundary element kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AlmElem {
    Integer,
    Float,
    Boolean,
    String,
    Any,
}

impl AlmElem {
    /// The `ALM_ARG_*` code for this kind.
    pub fn kind(self) -> i32 {
        match self {
            AlmElem::Integer => ALM_ARG_INT,
            AlmElem::Float => ALM_ARG_FLOAT,
            AlmElem::Boolean => ALM_ARG_BOOL,
            AlmElem::String => ALM_ARG_STRING,
            AlmElem::Any => ALM_ARG_ANY,
        }
    }
}

pub const ALM_ARG_NONE: i32 = -1;
pub const ALM_ELEM_TABLE: u8 = 5;
pub const ALM_ELEM_UNDECIDED: u8 = 6;

/// Single source of truth for ALM argument kinds, element mappings,
/// byte widths, and diagnostic labels.
#[macro_export]
macro_rules! define_alm_kinds {
    ($(
        $const_name:ident = $id:literal => {
            elem: $elem:ident,
            esize: $esize:literal,
            short: $short:literal,
            words: $words:literal,
            table: $table:literal $(,)?
        }
    ),* $(,)?) => {
        $( pub const $const_name: i32 = $id; )*

        pub fn arg_kind_of(elem: &AlmElem) -> i32 {
            match elem {
                $( AlmElem::$elem => $const_name, )*
            }
        }

        pub fn elem_of_kind(kind: i32) -> Option<AlmElem> {
            match kind {
                $( $const_name => Some(AlmElem::$elem), )*
                _ => None,
            }
        }

        pub const fn arg_kind_esize(kind: i32) -> usize {
            match kind {
                $( $const_name => $esize, )*
                _ => 8,
            }
        }

        pub const fn arg_kind_short(kind: i32) -> &'static str {
            match kind {
                $( $const_name => $short, )*
                _ => "unknown",
            }
        }

        pub const fn arg_kind_words(kind: i32) -> &'static str {
            match kind {
                $( $const_name => $words, )*
                _ => "integers (64-bit)",
            }
        }

        pub const fn arg_kind_table(kind: i32) -> &'static str {
            match kind {
                $( $const_name => $table, )*
                _ => "Table<Integer>",
            }
        }
    };
}

define_alm_kinds! {
    ALM_ARG_INT = 0 => {
        elem: Integer,
        esize: 8,
        short: "int",
        words: "integers (64-bit)",
        table: "Table<Integer>",
    },
    ALM_ARG_FLOAT = 1 => {
        elem: Float,
        esize: 8,
        short: "float",
        words: "numbers (64-bit floats)",
        table: "Table<Float>",
    },
    ALM_ARG_BOOL = 2 => {
        elem: Boolean,
        esize: 1,
        short: "bool",
        words: "booleans ('true'/'false')",
        table: "Table<Boolean>",
    },
    ALM_ARG_STRING = 3 => {
        elem: String,
        esize: 8,
        short: "string",
        words: "strings (any word)",
        table: "Table<String>",
    },
    ALM_ARG_ANY = 4 => {
        elem: Any,
        esize: 16,
        short: "any",
        words: "int, float, bool, or string words",
        table: "Table<Any>",
    },
}

// ---------------------------------------------------------------------------
// String keys — the FNV-1a-64 law under `i64::MIN`, masked to 62 bits.

/// Mirror `rt.rs:1262`, verbatim: FNV-1a-64 under `i64::MIN`, masked
/// to 62 bits.
pub const STR_KEY_TAG: i64 = i64::MIN;

/// The null handle's key: a NULL string reads as empty everywhere else
/// in the runtime (len, concat, print), so it keys as the empty string
/// too — a missing record cell and `t[""]` are one slot, and the skey
/// lanes never see an untagged value.
pub const EMPTY_STR_KEY: i64 = str_key_of_bytes(b"");

#[inline]
pub fn is_str_key(index: i64) -> bool {
    (index & (3i64 << 62)) == STR_KEY_TAG
}

/// Mirror `rt.rs:1279–1285`, verbatim.
pub const fn str_key_of_bytes(bytes: &[u8]) -> i64 {
    let mut h: u64 = 14695981039346656037;
    let mut i: usize = 0;
    while i < bytes.len() {
        h ^= bytes[i] as u64;
        h = h.wrapping_mul(1099511628211);
        i += 1;
    }
    (STR_KEY_TAG as u64 | (h & 0x3FFF_FFFF_FFFF_FFFF)) as i64
}

// ---------------------------------------------------------------------------
// The packed `Any` cell: a 64-bit payload with a 32-bit kind tag above.

#[inline]
pub fn any_pack(tag: i32, payload: u64) -> i128 {
    ((tag as i64 as i128) << 64) | (payload as i128)
}

#[inline]
pub fn any_tag(v: i128) -> i32 {
    (v >> 64) as i32
}

#[inline]
pub fn any_payload(v: i128) -> u64 {
    v as u64
}

/// The boundary word classifier: how one host word parses.
pub enum AnyWord {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str,
}

/// Classify one host word: an i64 literal first, then an f64 literal,
/// then the two boolean words — anything else is a string word (the
/// caller interns it).
pub fn classify_word(w: &[u8]) -> AnyWord {
    if let Ok(s) = std::str::from_utf8(w) {
        if let Ok(v) = s.parse::<i64>() {
            return AnyWord::Int(v);
        }
        if let Ok(v) = s.parse::<f64>() {
            return AnyWord::Float(v);
        }
        match s {
            "true" => return AnyWord::Bool(true),
            "false" => return AnyWord::Bool(false),
            _ => {}
        }
    }
    AnyWord::Str
}

/// The C-facing pack: the same law, one exported spelling the host
/// drivers bind.
pub fn alm_any_pack(tag: i32, payload: u64) -> i128 {
    any_pack(tag, payload)
}

// ---------------------------------------------------------------------------
// The `AlmTable` header ABI — the 56-byte layout the compiler's
// emitter, the runtime and the host all traffic.

/// The `AlmTable` layout: a table is a pointer; an undecided cell is
/// one byte; only Any widens.
pub const ALM_TABLE_SIZE: usize = 56;
pub const ALM_TABLE_DATA_OFFSET: usize = 0;
pub const ALM_TABLE_LEN_OFFSET: usize = 8;
pub const ALM_TABLE_RESERVE_OFFSET: usize = 16;
pub const ALM_TABLE_ESIZE_OFFSET: usize = 24;
/// The mode byte: `0` dense, `1` sparse.
pub const ALM_TABLE_MODE_OFFSET: usize = 32;
pub const ALM_TABLE_CONTAINS_TABLES_OFFSET: usize = 33;
pub const ALM_TABLE_ELEM_KIND_OFFSET: usize = 34;
/// [len-run] The `LenPolicy` byte — the first of the five free padding
/// bytes (35..39), claimed without moving any live field.
pub const ALM_TABLE_LEN_POLICY_OFFSET: usize = 35;
pub const ALM_TABLE_SPARSE_MAP_OFFSET: usize = 40;
pub const ALM_TABLE_BORDER_OFFSET: usize = 48;

/// Mirror `rt.rs:38–53`, verbatim in shape: the raw byte-discriminant
/// mirror of `AlmTable`, so a header read never materializes an invalid
/// `TableMode` discriminant. The boundary host reads a live table's
/// `len`, `esize` and `contains_tables` through it.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct RawAlmTable {
    pub data: *mut u8,
    pub len: i64,
    pub reserve: usize,
    pub esize: usize,
    pub mode: u8,
    pub contains_tables: u8,
    pub elem_kind: u8,
    pub len_policy: u8,
    pub sparse_map: *mut HashMap<i64, u128>,
    pub border: i64,
}

const _: () = {
    use std::mem::{offset_of, size_of};
    assert!(
        size_of::<RawAlmTable>() == ALM_TABLE_SIZE,
        "AlmTable must stay the 56-byte ABI"
    );

    macro_rules! assert_abi_offsets {
        ($( $field:ident == $off:expr ),* $(,)?) => {
            $( assert!(offset_of!(RawAlmTable, $field) == $off); )*
        };
    }

    assert_abi_offsets! {
        data == ALM_TABLE_DATA_OFFSET,
        len == ALM_TABLE_LEN_OFFSET,
        reserve == ALM_TABLE_RESERVE_OFFSET,
        esize == ALM_TABLE_ESIZE_OFFSET,
        mode == ALM_TABLE_MODE_OFFSET,
        contains_tables == ALM_TABLE_CONTAINS_TABLES_OFFSET,
        elem_kind == ALM_TABLE_ELEM_KIND_OFFSET,
        len_policy == ALM_TABLE_LEN_POLICY_OFFSET,
        sparse_map == ALM_TABLE_SPARSE_MAP_OFFSET,
        border == ALM_TABLE_BORDER_OFFSET,
    }
};

// ---------------------------------------------------------------------------
// The table `flags` byte — the one byte `alm_tbl_new` decodes.

/// `flags & 0x01`: the table is born sparse (its map is the storage).
pub const TABLE_FLAG_SPARSE: u8 = 0x01;
/// The elem-kind field's shift inside the flags byte.
pub const TABLE_FLAG_ELEM_KIND_SHIFT: u8 = 1;
/// The elem-kind field's mask after the shift (`(flags >> 1) & 0x07`).
pub const TABLE_FLAG_ELEM_KIND_MASK: u8 = 0x07;
/// `flags & 0x80`: the header hosts rows (tables of tables).
pub const TABLE_FLAG_CONTAINS_TABLES: u8 = 0x80;
/// `flags & 0x10`: the table runs under the `--len=run` law — its
/// checked stores stamp the contiguous run border and its reserves
/// stamp nothing ([len-run]).
pub const TABLE_FLAG_LEN_RUN: u8 = 0x10;
/// `flags & 0x20`: the run law's lua keys are base 1 (`lua = phys + 1`).
pub const TABLE_FLAG_BASE1: u8 = 0x20;

/// [len-run] The virtualized unary len's per-table policy, decoded from
/// the flags byte at mint time — one byte in the header, zero globals.
#[repr(u8)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum LenPolicy {
    /// The reserve law: every store and reserve stamps `border = max`.
    #[default]
    Reserve = 0,
    /// The run law at base 0: a checked store stamps `border = index`
    /// only when `index == border + 1` (the contiguous prefix extends);
    /// reserves stamp nothing.
    RunBase0 = 1,
    /// The run law at base 1 (`lua = phys + 1`): a checked store stamps
    /// `border = lua` only when `lua == border + 1`; reserves stamp
    /// nothing.
    RunBase1 = 2,
}

// ---------------------------------------------------------------------------
// The C-ABI function-pointer typedefs the host resolves by `dlsym`.
// They read the header through `RawAlmTable` — the byte-discriminant
// mirror of the runtime's `AlmTable`, so host and runtime share one
// layout law from this crate.

/// The module's entry face: takes the boundary arg table, returns the
/// result table.
pub type AlmExec = unsafe extern "C" fn(args: *mut RawAlmTable) -> *mut RawAlmTable;
pub type AlmTblNew = unsafe extern "C" fn(esize: usize, flags: u8) -> *mut RawAlmTable;
pub type AlmTblSet = unsafe extern "C" fn(t: *mut RawAlmTable, index: i64, val: *const u8);
pub type AlmTblSetAny = unsafe extern "C" fn(t: *mut RawAlmTable, index: i64, val: i128);
pub type AlmTblGet =
    unsafe extern "C" fn(t: *mut RawAlmTable, index: i64, dst: *mut u8, esize: usize);
pub type AlmTblFree = unsafe extern "C" fn(t: *mut RawAlmTable);
pub type AlmStrIntern = unsafe extern "C" fn(s: *const u8, len: usize) -> *const u8;
pub type AlmArgKind = unsafe extern "C" fn() -> i32;

#[cfg(test)]
mod tests {
    use super::*;

    /// The five kinds and their codes.
    #[test]
    fn the_five_kinds_are_the_runtime_codes() {
        assert_eq!(AlmElem::Integer.kind(), 0);
        assert_eq!(AlmElem::Float.kind(), 1);
        assert_eq!(AlmElem::Boolean.kind(), 2);
        assert_eq!(AlmElem::String.kind(), 3);
        assert_eq!(AlmElem::Any.kind(), 4);
        assert_eq!(
            [
                ALM_ARG_NONE,
                ALM_ARG_INT,
                ALM_ARG_FLOAT,
                ALM_ARG_BOOL,
                ALM_ARG_STRING,
                ALM_ARG_ANY,
                ALM_ELEM_TABLE as i32,
                ALM_ELEM_UNDECIDED as i32,
            ],
            [-1, 0, 1, 2, 3, 4, 5, 6]
        );
        assert_eq!(arg_kind_of(&AlmElem::Any), ALM_ARG_ANY);
        assert_eq!(elem_of_kind(3), Some(AlmElem::String));
        assert_eq!(elem_of_kind(9), None);
        assert_eq!(arg_kind_esize(ALM_ARG_ANY), 16);
        assert_eq!(arg_kind_esize(ALM_ARG_BOOL), 1);
        assert_eq!(arg_kind_short(ALM_ARG_FLOAT), "float");
        assert_eq!(arg_kind_words(ALM_ARG_STRING), "strings (any word)");
        assert_eq!(arg_kind_table(ALM_ARG_BOOL), "Table<Boolean>");
        assert_eq!(arg_kind_table(99), "Table<Integer>");
    }

    /// `classify_word`: the integer/float/bool/string ladder's edges.
    #[test]
    fn classify_word_edges() {
        assert!(matches!(classify_word(b"7"), AnyWord::Int(7)));
        assert!(matches!(classify_word(b"-3"), AnyWord::Int(-3)));
        assert!(matches!(classify_word(b"2.5"), AnyWord::Float(_)));
        assert!(matches!(classify_word(b"true"), AnyWord::Bool(true)));
        assert!(matches!(classify_word(b"false"), AnyWord::Bool(false)));
        // `true` as a float attempt reads as a string word, not a bool
        // parse casualty — the ladder is i64, f64, then the two words.
        assert!(matches!(classify_word(b"1e3"), AnyWord::Float(_)));
        assert!(matches!(classify_word(b""), AnyWord::Str));
        assert!(matches!(classify_word(b"seven"), AnyWord::Str));
        assert!(matches!(classify_word(b"7abc"), AnyWord::Str));
        // The i64 range law: an out-of-range integer falls to float.
        assert!(matches!(
            classify_word(b"99999999999999999999"),
            AnyWord::Float(_)
        ));
    }

    /// The packed cell: tag above, payload below, round-trips.
    #[test]
    fn any_pack_round_trips() {
        let cell = alm_any_pack(ALM_ARG_STRING, 0xDEAD_BEEF);
        assert_eq!(any_tag(cell), ALM_ARG_STRING);
        assert_eq!(any_payload(cell), 0xDEAD_BEEF);
        assert_eq!(cell, alm_any_pack(ALM_ARG_STRING, 0xDEAD_BEEF));
        // A negative tag still rides the high half.
        let none = alm_any_pack(ALM_ARG_NONE, 0);
        assert_eq!(any_tag(none), ALM_ARG_NONE);
        assert_eq!(any_payload(none), 0);
    }

    /// The lock witness: 45 occurrences across 15 locks carry this
    /// exact key for `"x"`.
    #[test]
    fn the_str_key_witness_is_the_locks_witness() {
        assert_eq!(str_key_of_bytes(b"x"), -5808529385363204345);
        assert_eq!(EMPTY_STR_KEY, str_key_of_bytes(b""));
        assert_eq!(STR_KEY_TAG, i64::MIN);
        assert!(is_str_key(str_key_of_bytes(b"hello")));
        assert!(!is_str_key(0));
        assert!(!is_str_key(-1));
    }

    /// The header offsets, runtime-checked against the compile-time
    /// assert block above.
    #[test]
    fn raw_alm_table_offsets_are_the_law() {
        assert_eq!(size_of::<RawAlmTable>(), ALM_TABLE_SIZE);
        assert_eq!(size_of::<RawAlmTable>(), 56);
        // The len-policy byte lives in the padding: the policy codes
        // and the flag bits stay inside the free lanes.
        assert_eq!(ALM_TABLE_LEN_POLICY_OFFSET, 35);
    }
}
