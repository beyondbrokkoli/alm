//! The table cell emitters — mirror `backend.rs` @ 87aca4c: `emit_move`
//! (1118–1128), the cell dispatch (1131–1366), the get, set and fast-set
//! emitters with `checked_store` (1506–1774), and the fast-store tail
//! test (2059–2099). Mirror's `TableDecls` (1506–1517) is the used-set
//! since 8.2: a seam here `need`s its symbol by id (`decls.rs`).
//! (`L8_DESIGN.md` §3.)
//!
//! The port's one structural delta lives here. Mirror's fourteen
//! `CellSet`/`CellSetFast` arms are 194 lines of identical forwarding,
//! each differing only in the generic repr and in a `row_symbol` bool;
//! alm's one store (law 3) carries the face on the value, so the
//! dispatch is one match on `value.reg`, and the ownership proof reads
//! `attrs.face == Some(StoreFace::Row)`. A `Str` face is new here (it
//! became a `Ptr` before the mint in mirror) and emits the same text:
//! `ptr` storage, 8 bytes, unpacked, not a register face. The generic
//! emitters are verbatim.
use crate::abi::ALM_TABLE_MODE_OFFSET;
use crate::backend::decls::{SymId, Used};
use crate::ir::{
    AnyReg, BlockId, CellGet, Int, MoveRegs, Ptr, Reg, Repr, StoreAttrs, StoreFace, TableKey,
    TypedReg,
};
use crate::shape::LayoutVerdict;

pub(super) fn emit_move(m: &MoveRegs, code: &mut String) {
    match m {
        MoveRegs::Int { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Float { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Bool { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Str { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Ptr { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Byte { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Any { target, source } => Repr::emit_move(target, source, code),
    }
}
/// Mirror's `emit_cell_get` (backend.rs:1131–1170), verbatim: six
/// variants, one generic emitter.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_cell_get(
    g: &CellGet,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    match g {
        CellGet::Int {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Float {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Bool {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Ptr {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Byte {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Any {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
    }
}

/// Mirror's `emit_cell_set` (backend.rs:1319–1366), its seven arms in
/// one: the face rides `value.reg`, the ownership proof rides `attrs`.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_cell_set(
    table: &Reg<Ptr>,
    key: &TableKey,
    value: &TypedReg,
    attrs: &StoreAttrs,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    // The attribute is the ownership proof: a row store's refused
    // write reclaims its child through the row symbol; a handle
    // store's refused write drops.
    let row_symbol = attrs.face == Some(StoreFace::Row);
    // One call site for the seven faces: the generic emitter is
    // instantiated per arm, and the arm is the value's repr alone.
    macro_rules! store {
        ($value:expr) => {
            emit_table_set(table, key, $value, row_symbol, allocas, code, seam, decls)
        };
    }
    match &value.reg {
        AnyReg::Int(v) => store!(v),
        AnyReg::Float(v) => store!(v),
        AnyReg::Bool(v) => store!(v),
        AnyReg::Str(v) => store!(v),
        AnyReg::Ptr(v) => store!(v),
        AnyReg::Byte(v) => store!(v),
        AnyReg::Any(v) => store!(v),
    }
}

/// Mirror's `emit_cell_set_fast` (backend.rs:1173–1316), its seven arms
/// in one, on the same law as `emit_cell_set`.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_cell_set_fast(
    table: &Reg<Ptr>,
    key: &Reg<Int>,
    value: &TypedReg,
    attrs: &StoreAttrs,
    layout: &LayoutVerdict,
    cont: BlockId,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    needs_hdr_md: &mut bool,
    decls: &mut Used,
) {
    let row_symbol = attrs.face == Some(StoreFace::Row);
    macro_rules! store {
        ($value:expr) => {
            emit_table_set_fast(
                table,
                key,
                $value,
                row_symbol,
                layout,
                cont,
                allocas,
                code,
                seam,
                needs_hdr_md,
                decls,
            )
        };
    }
    match &value.reg {
        AnyReg::Int(v) => store!(v),
        AnyReg::Float(v) => store!(v),
        AnyReg::Bool(v) => store!(v),
        AnyReg::Str(v) => store!(v),
        AnyReg::Ptr(v) => store!(v),
        AnyReg::Byte(v) => store!(v),
        AnyReg::Any(v) => store!(v),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_table_get<E: Repr>(
    target: &Reg<E>,
    table: &Reg<Ptr>,
    index: &TableKey,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    let (sym, flag) = match (E::REG_FACE, index) {
        (true, TableKey::Int(_)) => ("alm_tbl_get_any", SymId::TblGetAny),
        (true, TableKey::Str(_)) => ("alm_tbl_get_any_skey", SymId::TblGetAnySkey),
        (false, TableKey::Int(_)) => ("alm_tbl_get", SymId::TblGet),
        (false, TableKey::Str(_)) => ("alm_tbl_get_skey", SymId::TblGetSkey),
    };
    decls.need(flag);
    if E::REG_FACE {
        code.push_str(&format!(
            "  %v{target} = call i128 @{sym}(ptr %v{table}, i64 %v{index})\n",
            target = target.id,
            sym = sym,
            table = table.id,
            index = index.id()
        ));
        return;
    }
    let ety = E::storage();
    let f = seam;

    allocas.push_str(&format!("  %ts{f}.dst = alloca {ety}\n", f = f, ety = ety));

    code.push_str(&format!(
        "  call void @{sym}(ptr %v{table}, i64 %v{index}, ptr %ts{f}.dst, i64 {esize})\n",
        sym = sym,
        f = f,
        table = table.id,
        index = index.id(),
        esize = E::esize()
    ));

    if E::IS_PACKED {
        code.push_str(&format!(
            "  %ts{f}.c = load i8, ptr %ts{f}.dst\n\
               %v{target} = icmp ne i8 %ts{f}.c, 0\n",
            f = f,
            target = target.id
        ));
    } else {
        code.push_str(&format!(
            "  %v{target} = load {ety}, ptr %ts{f}.dst\n",
            target = target.id,
            ety = ety,
            f = f
        ));
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_table_set_fast<E: Repr>(
    table: &Reg<Ptr>,
    index: &Reg<Int>,
    value: &Reg<E>,
    row_symbol: bool,
    layout: &LayoutVerdict,
    cont: BlockId,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    needs_hdr_md: &mut bool,
    decls: &mut Used,
) {
    *needs_hdr_md = true;
    let ety = E::storage();
    let f = seam;

    let cast_var = format!("%ts{}.c", f);

    let val_cast = if E::IS_PACKED {
        format!(
            "  {cv} = zext i1 %v{value} to i8\n",
            cv = cast_var,
            value = value.id
        )
    } else {
        String::new()
    };
    let val_use = if E::IS_PACKED {
        cast_var
    } else {
        format!("%v{value}", value = value.id)
    };

    if !E::REG_FACE {
        allocas.push_str(&format!("  %ts{f}.valp = alloca {ety}\n", f = f, ety = ety));
    }

    match layout {
        LayoutVerdict::Dense => {
            code.push_str(&format!(
                "{val_cast}\
                   %ts{f}.d = load ptr, ptr %v{table}, !alias.scope !0\n\
                   %ts{f}.s = getelementptr inbounds {ety}, ptr %ts{f}.d, i64 %v{index}\n\
                   store {ety} {val_use}, ptr %ts{f}.s, !noalias !0\n\
                   br label %b{cont}\n",
                val_cast = val_cast,
                f = f,
                table = table.id,
                index = index.id,
                ety = ety,
                val_use = val_use,
                cont = cont
            ));
        }
        LayoutVerdict::Sparse => {
            code.push_str(&format!(
                "{val_cast}\
                   {checked}\
                   br label %b{cont}\n",
                val_cast = val_cast,
                checked = checked_store::<E>(f, table, index, &val_use, ety, row_symbol, decls),
                cont = cont
            ));
        }
        _ => {
            code.push_str(&format!(
                "{val_cast}\
                   %ts{f}.modep = getelementptr inbounds i8, ptr %v{table}, i64 {mode}\n\
                   %ts{f}.mode = load i8, ptr %ts{f}.modep, !alias.scope !0\n\
                   %ts{f}.is_dense = icmp eq i8 %ts{f}.mode, 0\n\
                   br i1 %ts{f}.is_dense, label %bts{f}dense, label %bts{f}sparse\n\n\
                 bts{f}dense:\n\
                   %ts{f}.d = load ptr, ptr %v{table}, !alias.scope !0\n\
                   %ts{f}.s = getelementptr inbounds {ety}, ptr %ts{f}.d, i64 %v{index}\n\
                   store {ety} {val_use}, ptr %ts{f}.s, !noalias !0\n\
                   br label %b{cont}\n\n\
                 bts{f}sparse:\n\
                   {checked}\
                   br label %b{cont}\n",
                val_cast = val_cast,
                checked = checked_store::<E>(f, table, index, &val_use, ety, row_symbol, decls),
                mode = ALM_TABLE_MODE_OFFSET,
                f = f,
                table = table.id,
                index = index.id,
                ety = ety,
                val_use = val_use,
                cont = cont
            ));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn checked_store<E: Repr>(
    f: usize,
    table: &Reg<Ptr>,
    index: &Reg<Int>,
    val_use: &str,
    ety: &str,
    row_symbol: bool,
    decls: &mut Used,
) -> String {
    if E::REG_FACE {
        decls.need(SymId::TblSetAny);
        format!(
            "  call void @alm_tbl_set_any(ptr %v{table}, i64 %v{index}, i128 {v})\n",
            table = table.id,
            index = index.id,
            v = val_use
        )
    } else {
        // The admission gate proves this store's key lands at or after
        // zero, so the refuse arm is unreachable from the fast lane —
        // but the symbol still names the face, keeping the ownership
        // contract whole if the gate ever drifts.
        let sym = if row_symbol {
            decls.need(SymId::TblSetRow);
            "alm_tbl_set_row"
        } else {
            decls.need(SymId::TblSet);
            "alm_tbl_set"
        };
        format!(
            "  store {ety} {v}, ptr %ts{f}.valp\n\
               call void @{sym}(ptr %v{table}, i64 %v{index}, ptr %ts{f}.valp)\n",
            ety = ety,
            sym = sym,
            v = val_use,
            f = f,
            table = table.id,
            index = index.id
        )
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_table_set<E: Repr>(
    table: &Reg<Ptr>,
    index: &TableKey,
    value: &Reg<E>,
    row_symbol: bool,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    let (sym, flag) = match (E::REG_FACE, index) {
        (true, TableKey::Int(_)) => ("alm_tbl_set_any", SymId::TblSetAny),
        (true, TableKey::Str(_)) => ("alm_tbl_set_any_skey", SymId::TblSetAnySkey),
        // Both integer and string keys split Handle vs Row at the ABI
        // boundary: the row symbol carries the ownership proof for
        // refused int stores and displaced-child reclaims on overwrites
        // (including string-keyed row overwrites such as `t.x = {}; t.x = {}`).
        (false, TableKey::Int(_)) if row_symbol => ("alm_tbl_set_row", SymId::TblSetRow),
        (false, TableKey::Int(_)) => ("alm_tbl_set", SymId::TblSet),
        (false, TableKey::Str(_)) if row_symbol => ("alm_tbl_set_row_skey", SymId::TblSetRowSkey),
        (false, TableKey::Str(_)) => ("alm_tbl_set_skey", SymId::TblSetSkey),
    };
    decls.need(flag);
    if E::REG_FACE {
        code.push_str(&format!(
            "  call void @{sym}(ptr %v{table}, i64 %v{index}, i128 %v{value})\n",
            sym = sym,
            table = table.id,
            index = index.id(),
            value = value.id
        ));
        return;
    }
    let ety = E::storage();
    let f = seam;

    allocas.push_str(&format!("  %ts{f}.valp = alloca {ety}\n", f = f, ety = ety));

    if E::IS_PACKED {
        code.push_str(&format!(
            "  %ts{f}.z = zext i1 %v{value} to i8\n\
               store i8 %ts{f}.z, ptr %ts{f}.valp\n",
            f = f,
            value = value.id
        ));
    } else {
        code.push_str(&format!(
            "  store {ety} %v{value}, ptr %ts{f}.valp\n",
            ety = ety,
            value = value.id,
            f = f
        ));
    }
    code.push_str(&format!(
        "  call void @{sym}(ptr %v{table}, i64 %v{index}, ptr %ts{f}.valp)\n",
        sym = sym,
        table = table.id,
        index = index.id(),
        f = f
    ));
}

#[cfg(test)]
mod fast_store_tail_tests {
    use super::{emit_table_set, emit_table_set_fast};
    use crate::backend::decls::{SymId, Used};
    use crate::backend::seams::assert_labels_closed;
    use crate::ir::{Int, Ptr, Reg, StrKey, TableKey};
    use crate::shape::LayoutVerdict;

    #[test]
    fn skey_store_routes_row_and_handle_to_separate_symbols() {
        let table = Reg::<Ptr>::new(1);
        let key = TableKey::Str(Reg::<StrKey>::new(2));
        let value = Reg::<Ptr>::new(3);

        let mut allocas = String::new();
        let mut row_code = String::new();
        let mut row_decls = Used::default();
        emit_table_set::<Ptr>(
            &table,
            &key,
            &value,
            true,
            &mut allocas,
            &mut row_code,
            0,
            &mut row_decls,
        );
        assert!(row_code.contains("@alm_tbl_set_row_skey("));
        assert!(row_decls.has(SymId::TblSetRowSkey));
        assert!(!row_decls.has(SymId::TblSetSkey));

        let mut handle_code = String::new();
        let mut handle_decls = Used::default();
        emit_table_set::<Ptr>(
            &table,
            &key,
            &value,
            false,
            &mut allocas,
            &mut handle_code,
            1,
            &mut handle_decls,
        );
        assert!(handle_code.contains("@alm_tbl_set_skey("));
        assert!(handle_decls.has(SymId::TblSetSkey));
        assert!(!handle_decls.has(SymId::TblSetRowSkey));
    }

    #[test]
    fn growing_diamond_closes_into_the_real_cont_block() {
        let table = Reg::<Ptr>::new(1);
        let index = Reg::<Int>::new(2);
        let value = Reg::<Int>::new(3);
        let mut allocas = String::new();
        let mut code = String::new();
        let mut hdr_md = false;
        let mut decls = Used::default();
        emit_table_set_fast::<Int>(
            &table,
            &index,
            &value,
            false,
            &LayoutVerdict::Growing,
            5,
            &mut allocas,
            &mut code,
            7,
            &mut hdr_md,
            &mut decls,
        );
        assert_eq!(code.matches("br label %b5").count(), 2);
        assert!(!code.contains("cont:"));
        assert_labels_closed(&format!(
            "define ptr @f() {{\n\
             entry:\n\
             \x20 br label %b9\n\
             \nb9:\n{code}\
             b5:\n\
             \x20 ret ptr null\n\
             }}\n"
        ));
    }
}
