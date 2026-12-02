//! The `[abi]` home — the compile-time runtime facts the IR, the
//! skeleton reader and the lowerer share. The ABI contract itself is
//! the zero-dependency `alm-abi` crate, re-exported here whole; this
//! module keeps only the two compiler-only helpers that read the
//! shape lattice's `Ty` (a type the ABI crate must never know).

pub use alm_abi::*;

use crate::shape::Ty;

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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::NodeId;

    /// `L7_BRIEF_7.1.md` §2A: the five kinds and their codes — the
    /// re-export path pins them beside the SSOT's own tests.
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
    /// 15 locks carry this exact key for `"x"` — pinned through the
    /// re-export, too.
    #[test]
    fn the_str_key_witness_is_the_locks_witness() {
        assert_eq!(str_key_of_bytes(b"x"), -5808529385363204345);
        assert_eq!(EMPTY_STR_KEY, str_key_of_bytes(b""));
        assert_eq!(STR_KEY_TAG, i64::MIN);
    }
}
