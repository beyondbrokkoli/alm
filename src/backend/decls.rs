//! The runtime ABI registry — P2 (b), the L8 cure for the hand-kept ABI
//! cross-product (`REBASE_PLAN.md` §1.1). Every symbol a module may
//! declare, its C name and its `declare` line, and the used-set the
//! emitter collects. The head is derived from the used-set by iterating
//! the registry, so the declare set and the used set are one by
//! construction: nothing is declared without a use, and nothing is
//! called without a declare. The registry is the whole vocabulary: the
//! six print declares of the `out` preamble are rows too, so no
//! `declare` text is written anywhere else.
//!
//! Mirror keeps this as nine `TableDecls` bools and thirty-odd
//! `needs_*` locals, one hand-written `if` per declare (`M:948–1072`,
//! `M:1506–1517`). The registry's order is mirror's head order — law 7
//! of `L8_DESIGN.md` §3 — and the lock leg is the proof that not one
//! byte moved (`tests/ll_locks.rs`). The pins below and
//! `tests/rt_abi.rs` read the law back off the registry and the text.

/// The vocabulary and the registry, from one list: a symbol added here
/// has its C name and its declare line in the same row, and the order
/// of rows is the order of the head — the anchor's own intern after the
/// head, the print preamble after it.
macro_rules! runtime_symbols {
    ( $( $id:ident => $name:literal => $decl:literal ),* $(,)? ) => {
        /// A runtime symbol a module may declare, in head declare order.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum SymId {
            $( $id, )*
        }

        impl SymId {
            /// Every symbol, in registry order.
            pub const ALL: &'static [SymId] = &[ $( SymId::$id, )* ];

            /// The symbol's C name, without the `@`.
            pub const fn name(self) -> &'static str {
                match self {
                    $( SymId::$id => $name, )*
                }
            }
        }

        /// The registry: each symbol beside its `declare` line.
        pub const RT_ABI: &[(SymId, &str)] = &[ $( (SymId::$id, $decl), )* ];
    };
}

runtime_symbols! {
    Floor => "llvm.floor.f64" => "declare double @llvm.floor.f64(double)",
    TblNew => "alm_tbl_new" => "declare ptr @alm_tbl_new(i64, i8)",
    TblReserve => "alm_tbl_reserve" => "declare void @alm_tbl_reserve(ptr, i64)",
    TblReserveWidened => "alm_tbl_reserve_widened" => "declare void @alm_tbl_reserve_widened(ptr, i64, i64)",
    TblFree => "alm_tbl_free" => "declare void @alm_tbl_free(ptr)",
    TblFreeExcept => "alm_tbl_free_except" => "declare void @alm_tbl_free_except(ptr, ptr)",
    TblFreeExceptN => "alm_tbl_free_except_n" => "declare void @alm_tbl_free_except_n(ptr, ptr, i64)",
    TblGet => "alm_tbl_get" => "declare void @alm_tbl_get(ptr, i64, ptr, i64)",
    TblSet => "alm_tbl_set" => "declare void @alm_tbl_set(ptr, i64, ptr)",
    TblSetRow => "alm_tbl_set_row" => "declare void @alm_tbl_set_row(ptr, i64, ptr)",
    TblGetAny => "alm_tbl_get_any" => "declare i128 @alm_tbl_get_any(ptr, i64)",
    TblSetAny => "alm_tbl_set_any" => "declare void @alm_tbl_set_any(ptr, i64, i128)",
    TblGetSkey => "alm_tbl_get_skey" => "declare void @alm_tbl_get_skey(ptr, i64, ptr, i64)",
    TblSetSkey => "alm_tbl_set_skey" => "declare void @alm_tbl_set_skey(ptr, i64, ptr)",
    TblSetRowSkey => "alm_tbl_set_row_skey" => "declare void @alm_tbl_set_row_skey(ptr, i64, ptr)",
    TblGetAnySkey => "alm_tbl_get_any_skey" => "declare i128 @alm_tbl_get_any_skey(ptr, i64)",
    TblSetAnySkey => "alm_tbl_set_any_skey" => "declare void @alm_tbl_set_any_skey(ptr, i64, i128)",
    StrLen => "alm_str_len" => "declare i64 @alm_str_len(ptr)",
    StrConcat => "alm_str_concat" => "declare ptr @alm_str_concat(ptr, ptr)",
    AssertGuard => "alm_assert_guard" => "declare void @alm_assert_guard(i64, ptr)",
    ErrorRaise => "alm_error_raise" => "declare void @alm_error_raise(ptr)",
    StrToNumber => "alm_str_tonumber" => "declare i64 @alm_str_tonumber(ptr)",
    SysAllocCount => "sys_alloc_count" => "declare i64 @sys_alloc_count()",
    SysExecCount => "sys_exec_count" => "declare i64 @sys_exec_count()",
    CoroCreate => "alm_coro_create" => "declare i64 @alm_coro_create(ptr)",
    CoroResume => "alm_coro_resume" => "declare i64 @alm_coro_resume(i64, ptr)",
    CoroYield => "alm_coro_yield" => "declare i64 @alm_coro_yield(i64)",
    CoroStatus => "alm_coro_status" => "declare ptr @alm_coro_status(i64)",
    CoroClose => "alm_coro_close" => "declare i64 @alm_coro_close(i64)",
    FfiLoad => "alm_ffi_load" => "declare ptr @alm_ffi_load(ptr)",
    FfiArgKind => "alm_ffi_arg_kind" => "declare i64 @alm_ffi_arg_kind(ptr)",
    FfiCall => "alm_ffi_call" => "declare void @alm_ffi_call(ptr, ptr, ptr)",
    AnyPrint => "alm_any_print" => "declare void @alm_any_print(i128)",
    AnyEq => "alm_any_eq" => "declare i32 @alm_any_eq(i128, i128)",
    AnyLen => "alm_any_len" => "declare i64 @alm_any_len(i128)",
    TblLen => "alm_tbl_len" => "declare i64 @alm_tbl_len(ptr)",
    TblBorderSet => "alm_tbl_border_set" => "declare void @alm_tbl_border_set(ptr, i64)",
    AnyFromInt => "alm_any_from_int" => "declare i128 @alm_any_from_int(i64)",
    AnyFromFloat => "alm_any_from_float" => "declare i128 @alm_any_from_float(double)",
    AnyFromBool => "alm_any_from_bool" => "declare i128 @alm_any_from_bool(i8)",
    AnyFromStr => "alm_any_from_str" => "declare i128 @alm_any_from_str(ptr)",
    DbgValue => "llvm.dbg.value" => "declare void @llvm.dbg.value(metadata, metadata, metadata)",
    DivZeroGuard => "alm_div_zero_guard" => "declare void @alm_div_zero_guard(i64)",
    StrRegister => "alm_str_register" => "declare void @alm_str_register(ptr, i64)",
    StrKey => "alm_str_key" => "declare i64 @alm_str_key(ptr)",
    ExecMain => "alm_exec_main" => "declare i32 @alm_exec_main(i32, ptr, i32, ptr)",
    StrIntern => "alm_str_intern" => "declare ptr @alm_str_intern(ptr, i64)",
    PrintInt => "alm_print_int" => "declare void @alm_print_int(i64)",
    PrintFloat => "alm_print_float" => "declare void @alm_print_float(double)",
    PrintBool => "alm_print_bool" => "declare void @alm_print_bool(i1)",
    PrintString => "alm_print_string" => "declare void @alm_print_string(ptr)",
    PrintSep => "alm_print_sep" => "declare void @alm_print_sep()",
    PrintNl => "alm_print_nl" => "declare void @alm_print_nl()",
}

/// The length law: the registry covers the vocabulary exactly once.
const _: () = assert!(RT_ABI.len() == SymId::ALL.len());

/// The head's rows: everything before the anchor's own intern. The
/// intern is declared by the anchor, never by the head; the print
/// preamble follows it.
const HEAD: usize = SymId::StrIntern as usize;

/// The five coroutine symbols are declared together, as mirror
/// declares them: any one used, all five declared.
pub const CORO: [SymId; 5] = [
    SymId::CoroCreate,
    SymId::CoroResume,
    SymId::CoroYield,
    SymId::CoroStatus,
    SymId::CoroClose,
];

/// The anchor's gap-fills, in its own order: the four table symbols the
/// host dlsyms, declared when the head has not. (The fifth, the intern,
/// the anchor always declares.)
pub const ANCHOR_GAPS: [SymId; 4] = [SymId::TblNew, SymId::TblSet, SymId::TblGet, SymId::TblFree];

/// The `out` preamble's print declares, in its order: unconditional in
/// every module, whatever it prints.
pub const PRINTS: [SymId; 6] = [
    SymId::PrintInt,
    SymId::PrintFloat,
    SymId::PrintBool,
    SymId::PrintString,
    SymId::PrintSep,
    SymId::PrintNl,
];

/// A symbol's `declare` line, without its newline.
pub fn decl(id: SymId) -> &'static str {
    RT_ABI[id as usize].1
}

/// The used-set: which runtime symbols the module calls. `need` is the
/// only setter below the walk, and the declare sections are derived —
/// never assembled by hand.
#[derive(Debug)]
pub(super) struct Used {
    needed: [bool; SymId::ALL.len()],
}

impl Default for Used {
    fn default() -> Self {
        Self {
            needed: [false; SymId::ALL.len()],
        }
    }
}

impl Used {
    pub(super) fn need(&mut self, id: SymId) {
        self.needed[id as usize] = true;
    }

    pub(super) fn need_all(&mut self, ids: &[SymId]) {
        for id in ids {
            self.need(*id);
        }
    }

    pub(super) fn has(&self, id: SymId) -> bool {
        self.needed[id as usize]
    }

    /// The head: every used symbol's declare line, in registry order.
    pub(super) fn head(&self) -> String {
        let mut head = String::new();
        for &(id, line) in &RT_ABI[..HEAD] {
            if self.has(id) {
                head.push_str(line);
                head.push('\n');
            }
        }
        head
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The length law and the order law: fifty-three rows, one per symbol,
    /// in `SymId` order — the head's order is the registry's. A symbol
    /// joining or leaving the ABI is a conscious change and moves this
    /// number.
    #[test]
    fn the_registry_is_the_vocabulary_in_order() {
        assert_eq!(SymId::ALL.len(), 53);
        assert_eq!(RT_ABI.len(), SymId::ALL.len());
        for (index, &(id, line)) in RT_ABI.iter().enumerate() {
            assert_eq!(id as usize, index, "row {index} is out of SymId order");
            assert!(line.starts_with("declare "), "{line}");
        }
        // The three ranges, in order: the head's forty-six, the
        // anchor's intern, the print preamble's six.
        assert_eq!(HEAD, 46);
        assert_eq!(RT_ABI[HEAD].0, SymId::StrIntern);
        assert_eq!(PRINTS.map(|id| id as usize), [47, 48, 49, 50, 51, 52]);
    }

    /// A row cannot drift from the text beside it: every declare line
    /// names its own symbol.
    #[test]
    fn every_row_names_its_own_symbol() {
        for &(id, line) in RT_ABI {
            let called = format!("@{}(", id.name());
            assert!(line.contains(&called), "{line:?} does not name {called}");
        }
    }

    /// The head is the used-set in registry order, whatever order the
    /// uses arrived in; an empty set is an empty head.
    #[test]
    fn the_head_is_the_used_set_in_registry_order() {
        assert_eq!(Used::default().head(), "");
        let mut used = Used::default();
        used.need(SymId::StrKey);
        used.need(SymId::TblNew);
        assert_eq!(
            used.head(),
            "declare ptr @alm_tbl_new(i64, i8)\n\
             declare i64 @alm_str_key(ptr)\n"
        );
        assert!(!used.has(SymId::TblFree));
    }

    /// The anchor's intern and the print preamble are the head's
    /// outside: needing them puts nothing in it.
    #[test]
    fn the_intern_and_the_prints_are_outside_the_head() {
        let mut used = Used::default();
        used.need(SymId::StrIntern);
        used.need_all(&PRINTS);
        assert_eq!(used.head(), "");
        // and the preamble reads back as mirror wrote it
        let mut preamble = String::new();
        for id in PRINTS {
            preamble.push_str(decl(id));
            preamble.push('\n');
        }
        assert_eq!(
            preamble,
            "declare void @alm_print_int(i64)\n\
             declare void @alm_print_float(double)\n\
             declare void @alm_print_bool(i1)\n\
             declare void @alm_print_string(ptr)\n\
             declare void @alm_print_sep()\n\
             declare void @alm_print_nl()\n"
        );
    }

    /// The three fixed lists are registry rows; the anchor's five names
    /// are the host's dlsym contract, in the anchor's order.
    #[test]
    fn the_fixed_lists_are_registry_rows() {
        for id in CORO.iter().chain(ANCHOR_GAPS.iter()).chain(PRINTS.iter()) {
            assert_eq!(RT_ABI[*id as usize].0, *id);
        }
        let mut names: Vec<&str> = ANCHOR_GAPS.iter().map(|id| id.name()).collect();
        names.push(SymId::StrIntern.name());
        assert_eq!(
            names,
            [
                "alm_tbl_new",
                "alm_tbl_set",
                "alm_tbl_get",
                "alm_tbl_free",
                "alm_str_intern"
            ]
        );
    }
}
