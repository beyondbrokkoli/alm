#![allow(unsafe_op_in_unsafe_fn)]
//! The runtime: one `AlmTable` ABI, the span/VM machinery behind it, and
//! the exported C faces the compiled modules call. The subsystems live in
//! sibling modules (`table`, `vm`, `str`, `any`, `print_guard`, `exec`,
//! `ffi`, `coro`); this module owns the ABI types, the abort machinery
//! and the allocation census, and re-exports every old `rt::` path.

use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicUsize};
use std::sync::{Once, OnceLock};

pub use alm_abi::*;

pub mod any;
pub mod coro;
pub mod exec;
pub mod ffi;
pub mod print_guard;
pub mod str;
pub mod table;
#[cfg(test)]
pub mod tests;
pub mod vm;

#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TableMode {
    Dense = 0,
    Sparse = 1,
}

#[repr(C)]
pub struct AlmTable {
    pub data: *mut u8,
    pub len: i64,
    pub reserve: usize,
    pub esize: usize,
    pub mode: TableMode,
    pub contains_tables: u8,
    pub elem_kind: u8,
    /// [len-run] The virtualized unary len's policy, decoded from the
    /// flags byte at mint time — the padding byte at offset 35, no
    /// global anywhere.
    pub len_policy: LenPolicy,
    pub sparse_map: *mut HashMap<i64, u128>,
    pub border: i64,
}

const _: () = {
    use std::mem::{offset_of, size_of};
    // The runtime's header pinned directly against `alm-abi`'s offset
    // law — one SSOT, asserted at both ends.
    assert!(
        size_of::<AlmTable>() == alm_abi::ALM_TABLE_SIZE,
        "AlmTable must stay the 56-byte ABI"
    );

    macro_rules! assert_abi_offsets {
        ($( $field:ident == $off:expr ),* $(,)?) => {
            $(
                assert!(offset_of!(AlmTable, $field) == $off);
            )*
        };
    }

    assert_abi_offsets! {
        data == alm_abi::ALM_TABLE_DATA_OFFSET,
        len == alm_abi::ALM_TABLE_LEN_OFFSET,
        reserve == alm_abi::ALM_TABLE_RESERVE_OFFSET,
        esize == alm_abi::ALM_TABLE_ESIZE_OFFSET,
        mode == alm_abi::ALM_TABLE_MODE_OFFSET,
        contains_tables == alm_abi::ALM_TABLE_CONTAINS_TABLES_OFFSET,
        elem_kind == alm_abi::ALM_TABLE_ELEM_KIND_OFFSET,
        len_policy == alm_abi::ALM_TABLE_LEN_POLICY_OFFSET,
        sparse_map == alm_abi::ALM_TABLE_SPARSE_MAP_OFFSET,
        border == alm_abi::ALM_TABLE_BORDER_OFFSET,
    }
};

impl AlmTable {
    /// The born-sparse record map: a `Sparse` table's whole storage,
    /// minted with the header at `alm_tbl_new` — never null, hence the
    /// `_mut` seam's expect.
    pub fn sparse_entries(&self) -> Option<&HashMap<i64, u128>> {
        debug_assert!(matches!(self.mode, TableMode::Sparse));
        unsafe { self.sparse_map.as_ref() }
    }

    pub fn sparse_entries_mut(&mut self) -> &mut HashMap<i64, u128> {
        debug_assert!(matches!(self.mode, TableMode::Sparse));
        unsafe {
            self.sparse_map
                .as_mut()
                .expect("a Sparse table owns its record map")
        }
    }

    /// The dense overflow park: far keys beyond `SPARSE_THRESHOLD` park
    /// here while `mode` stays `Dense`; the backing map materializes on
    /// the `_mut` seam only, so a mapless dense read is a
    /// no-allocation `None`. Design observation (kept, not fixed): this
    /// is the same backing map the string keys ride — a
    /// `string_keys_mut` insert materializes the park and vice versa;
    /// the roles are views, the storage is one map.
    pub fn dense_overflow(&self) -> Option<&HashMap<i64, u128>> {
        debug_assert!(matches!(self.mode, TableMode::Dense));
        unsafe { self.sparse_map.as_ref() }
    }

    pub fn dense_overflow_mut(&mut self) -> &mut HashMap<i64, u128> {
        debug_assert!(matches!(self.mode, TableMode::Dense));
        self.lazy_map()
    }

    /// The string-key entries: valid in either mode, the backing map
    /// again materialized lazily on the `_mut` seam (same map as the
    /// park — the design observation above).
    pub fn string_keys(&self) -> Option<&HashMap<i64, u128>> {
        unsafe { self.sparse_map.as_ref() }
    }

    pub fn string_keys_mut(&mut self) -> &mut HashMap<i64, u128> {
        self.lazy_map()
    }

    fn lazy_map(&mut self) -> &mut HashMap<i64, u128> {
        if self.sparse_map.is_null() {
            self.sparse_map = Box::into_raw(Box::new(HashMap::with_capacity(1)));
        }
        unsafe { self.sparse_map.as_mut().expect("the map was just minted") }
    }
}

pub(crate) static ALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);
pub(crate) static TOTAL_COUNT: AtomicUsize = AtomicUsize::new(0);

pub(crate) const EXEC_UNREGISTERED: i32 = -2;
pub(crate) static EXEC_ID: OnceLock<i32> = OnceLock::new();
pub(crate) static IS_EXE: AtomicBool = AtomicBool::new(false);
pub(crate) static LOCAL_LEAK_HOOK: Once = Once::new();

/// Centralized cold abort handler to keep hot paths compact.
#[cold]
#[inline(never)]
pub(crate) fn fatal_abort(msg: std::fmt::Arguments<'_>) -> ! {
    eprintln!("{msg}");
    std::process::abort();
}

macro_rules! alm_fatal {
    ($($arg:tt)*) => {
        fatal_abort(format_args!($($arg)*))
    };
}
pub(crate) use alm_fatal;

pub use any::*;
pub use coro::*;
pub use exec::*;
pub use ffi::*;
pub use print_guard::*;
pub use str::*;
pub use table::*;
pub use vm::*;
