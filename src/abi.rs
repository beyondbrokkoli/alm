//! The `[abi]` home — the compile-time runtime facts the IR, the
//! skeleton reader and the lowerer share, re-homed once and verbatim
//! from mirror's runtime (`rt.rs`, `lib.rs`) and backend
//! (`elem_size`/`elem_kind_code`). L8's backend and L9's runtime read
//! these — never re-declare them (`L7_PORT_MAP.md` §2).

use crate::shape::Ty;

/// The boundary element kinds — mirror `lib.rs`, verbatim.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AlmElem {
    Integer,
    Float,
    Boolean,
    String,
    Any,
}

impl AlmElem {
    /// Mirror's `rt::arg_kind_of`, as a method: the `ALM_ARG_*` code.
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

pub const ALM_ARG_INT: i32 = 0;
pub const ALM_ARG_FLOAT: i32 = 1;
pub const ALM_ARG_BOOL: i32 = 2;
pub const ALM_ARG_STRING: i32 = 3;
pub const ALM_ARG_ANY: i32 = 4;

/// Mirror `backend.rs:14–21`, verbatim: a table is a pointer; an
/// undecided cell is one byte; only Any widens.
pub fn elem_size(ty: &Ty) -> u32 {
    match ty {
        Ty::Bool => 1,
        Ty::Unknown(_) => 1,
        Ty::Any => 16,
        _ => 8,
    }
}

/// Mirror `backend.rs:23–31`, verbatim: the kind bits a `TableNew`
/// flags byte shifts left by one.
pub fn elem_kind_code(ty: &Ty) -> u8 {
    match ty {
        Ty::Int => ALM_ARG_INT as u8,
        Ty::Flt => ALM_ARG_FLOAT as u8,
        Ty::Bool => ALM_ARG_BOOL as u8,
        Ty::Str => ALM_ARG_STRING as u8,
        Ty::Any => ALM_ARG_ANY as u8,
        Ty::Tbl(_) => ALM_ELEM_TABLE,
        _ => ALM_ELEM_UNDECIDED,
    }
}

/// Mirror `rt.rs:1262`, verbatim: FNV-1a-64 under `i64::MIN`, masked
/// to 62 bits.
pub const STR_KEY_TAG: i64 = i64::MIN;

/// The null handle's key: a NULL string reads as empty everywhere
/// else in the runtime (len, concat, print), so it keys as the empty
/// string too — a missing record cell and `t[""]` are one slot, and
/// the skey lanes never see an untagged value.
pub const EMPTY_STR_KEY: i64 = str_key_of_bytes(b"");

/// Mirror `rt.rs:1279–1285`, verbatim.
pub const fn str_key_of_bytes(bytes: &[u8]) -> i64 {
    let mut h: u64 = 14695981039346656037;
    let mut i = 0;
    while i < bytes.len() {
        h ^= bytes[i] as u64;
        h = h.wrapping_mul(1099511628211);
        i += 1;
    }
    (STR_KEY_TAG as u64 | (h & 0x3FFF_FFFF_FFFF_FFFF)) as i64
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::NodeId;

    /// `L7_BRIEF_7.1.md` §2A: the five kinds and their codes.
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
    }

    /// The esize law: Bool 1, an undecided 1, Any 16, everything else 8.
    #[test]
    fn elem_size_is_the_runtime_width() {
        assert_eq!(elem_size(&Ty::Bool), 1);
        assert_eq!(elem_size(&Ty::Unknown(0)), 1);
        assert_eq!(elem_size(&Ty::Any), 16);
        for ty in [
            Ty::Int,
            Ty::Flt,
            Ty::Str,
            Ty::Tbl(Box::new(Ty::Int)),
            Ty::Ffi,
            Ty::FfiLib,
            Ty::Async,
            Ty::Closure(NodeId(0)),
            Ty::Conflict,
            Ty::Pending,
        ] {
            assert_eq!(elem_size(&ty), 8, "{ty:?}");
        }
    }

    /// The kind law: the two non-one-to-one arms are the point — a
    /// table is 5, and everything unmapped is 6.
    #[test]
    fn elem_kind_code_is_the_flags_shift() {
        assert_eq!(elem_kind_code(&Ty::Int), 0);
        assert_eq!(elem_kind_code(&Ty::Flt), 1);
        assert_eq!(elem_kind_code(&Ty::Bool), 2);
        assert_eq!(elem_kind_code(&Ty::Str), 3);
        assert_eq!(elem_kind_code(&Ty::Any), 4);
        assert_eq!(elem_kind_code(&Ty::Tbl(Box::new(Ty::Int))), 5);
        for ty in [
            Ty::Unknown(0),
            Ty::Ffi,
            Ty::FfiLib,
            Ty::Async,
            Ty::Closure(NodeId(0)),
            Ty::Conflict,
            Ty::Pending,
        ] {
            assert_eq!(elem_kind_code(&ty), 6, "{ty:?}");
        }
    }

    /// The lock witness (`L7_BRIEF_7.1.md` §2A): 45 occurrences across
    /// 15 locks carry this exact key for `"x"`.
    #[test]
    fn the_str_key_witness_is_the_locks_witness() {
        assert_eq!(str_key_of_bytes(b"x"), -5808529385363204345);
        assert_eq!(EMPTY_STR_KEY, str_key_of_bytes(b""));
        assert_eq!(STR_KEY_TAG, i64::MIN);
    }
}
