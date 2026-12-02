//! The lowerer's bridges — mirror `src/lowerer/bridges.rs` @ 87aca4c,
//! re-seated at 7.4 (law 4). Two halves, one layer to the impl files:
//!
//! - **The mints** are not here. They are `crate::ir::bridges`, the
//!   only place an `Instruction` is built, re-exported below so every
//!   `impl_*.rs` spells `bridges::load_int(…)` for the whole bridge
//!   layer. This file calls them `mint::` to keep the two halves
//!   legible side by side.
//! - **The stateful helpers** stay, as mirror wrote them: the `*_of`
//!   narrowings and the operand pairings are verbatim; the emitting
//!   half (`num3`, `table_get`, the stores, the reserve) now hands its
//!   registers to a mint instead of writing an instruction — and keeps
//!   the emission order exactly (law 2).
//!
//! The one store (law 3) is minted in `table_set` and `table_set_fast`
//! alone: the value's register is checked against the table's elem
//! under the repr law, `StoreAttrs::of` decides the ownership face by
//! the elem face, and the nine callers keep their calls.
//!
//! The lane decision (7.5, law 5) lives here beside the store's one
//! mint: `choose_store_lane` is the sole reader of the walk's
//! fast-store facts below the walk, returning `StoreLane::Fast` with
//! its proof or `StoreLane::Checked`.

use super::{IrLowerer, LowerError};

use crate::abi::LenPolicy;
use crate::ast::NodeId;
use crate::ir::bridges as mint;
use crate::ir::{
    Any, AnyReg, Bool, Byte, CellRepr, CellTy, CmpRepr, Float, Instruction, Int, NumRepr, Ptr, Reg,
    StoreAttrs, TableKey, Terminator, TypedReg,
};
use crate::shape::{KeyShape, LayoutVerdict, ShapeFacts, Ty};
use crate::surface::{LenMode, Surface};

/// The mints, under the bridge layer's own name: the impl files write
/// `bridges::<mint>` and never meet a payload enum or an `Instr`.
pub(super) use crate::ir::bridges::*;
pub(super) fn int_of(r: AnyReg) -> Result<Reg<Int>, LowerError> {
    match r {
        AnyReg::Int(x) => Ok(x),
        _ => repr_mismatch("an Integer operand position"),
    }
}

pub(super) fn float_of(r: AnyReg) -> Result<Reg<Float>, LowerError> {
    match r {
        AnyReg::Float(x) => Ok(x),
        _ => repr_mismatch("a Float operand position"),
    }
}

pub(super) fn bool_of(r: AnyReg) -> Result<Reg<Bool>, LowerError> {
    match r {
        AnyReg::Bool(x) => Ok(x),
        _ => repr_mismatch("a Bool operand position"),
    }
}

pub(super) fn ptr_of(r: AnyReg) -> Result<Reg<Ptr>, LowerError> {
    match r {
        AnyReg::Ptr(x) => Ok(x),
        _ => {
            crate::alm_dbgln!("[lower] ptr_of got {r:?}");
            repr_mismatch("a table-header operand position")
        }
    }
}

pub(super) fn str_lane(r: AnyReg) -> Result<Reg<crate::ir::Str>, LowerError> {
    match r {
        AnyReg::Str(s) => Ok(s),
        AnyReg::Ptr(p) => Ok(Reg::new(p.id)),
        _ => repr_mismatch("a string operand position"),
    }
}

pub(super) fn pooled_ptr_of(r: AnyReg) -> Result<Reg<Ptr>, LowerError> {
    match r {
        AnyReg::Ptr(p) => Ok(p),
        AnyReg::Str(s) => Ok(Reg::new(s.id)),
        _ => repr_mismatch("a pooled-handle operand position"),
    }
}

pub(super) fn any_of(r: AnyReg) -> Result<Reg<Any>, LowerError> {
    match r {
        AnyReg::Any(x) => Ok(x),
        _ => repr_mismatch("a dynamic-cell operand position"),
    }
}

pub(super) fn string_repr(ty: &Ty, reg: AnyReg) -> AnyReg {
    if ty == &Ty::Str {
        match reg {
            AnyReg::Ptr(p) => AnyReg::Str(Reg::new(p.id)),
            other => other,
        }
    } else {
        reg
    }
}

fn repr_mismatch(where_: &str) -> ! {
    panic!(
        "{where_} received a different repr — the bridge faces and the \
         recorded elem types agree by construction (the repr law)"
    )
}

pub(super) enum NumPair {
    II(Reg<Int>, Reg<Int>),
    FF(Reg<Float>, Reg<Float>),
}

pub(super) fn num_pair(l: AnyReg, r: AnyReg) -> Result<NumPair, LowerError> {
    match (l, r) {
        (AnyReg::Int(a), AnyReg::Int(b)) => Ok(NumPair::II(a, b)),
        (AnyReg::Float(a), AnyReg::Float(b)) => Ok(NumPair::FF(a, b)),
        _ => repr_mismatch("arithmetic on"),
    }
}

pub(super) enum NumSingle {
    I(Reg<Int>),
    F(Reg<Float>),
}

pub(super) fn num_single(r: AnyReg) -> Result<NumSingle, LowerError> {
    match r {
        AnyReg::Int(a) => Ok(NumSingle::I(a)),
        AnyReg::Float(a) => Ok(NumSingle::F(a)),
        _ => repr_mismatch("negation of"),
    }
}

pub(super) enum OrdPair {
    II(Reg<Int>, Reg<Int>),
    FF(Reg<Float>, Reg<Float>),
    BB(Reg<Bool>, Reg<Bool>),
    SS(Reg<crate::ir::Str>, Reg<crate::ir::Str>),
    PP(Reg<Ptr>, Reg<Ptr>),
    AA(Reg<crate::ir::Any>, Reg<crate::ir::Any>),
}

pub(super) fn ord_pair(l: AnyReg, r: AnyReg) -> Result<OrdPair, LowerError> {
    match (l, r) {
        (AnyReg::Int(a), AnyReg::Int(b)) => Ok(OrdPair::II(a, b)),
        (AnyReg::Float(a), AnyReg::Float(b)) => Ok(OrdPair::FF(a, b)),
        (AnyReg::Bool(a), AnyReg::Bool(b)) => Ok(OrdPair::BB(a, b)),
        (AnyReg::Str(a), AnyReg::Str(b)) => Ok(OrdPair::SS(a, b)),
        (AnyReg::Ptr(a), AnyReg::Ptr(b)) => Ok(OrdPair::PP(a, b)),
        (AnyReg::Any(a), AnyReg::Any(b)) => Ok(OrdPair::AA(a, b)),
        (AnyReg::Str(a), AnyReg::Ptr(b)) => Ok(OrdPair::PP(Reg::new(a.id), b)),
        (AnyReg::Ptr(a), AnyReg::Str(b)) => Ok(OrdPair::PP(a, Reg::new(b.id))),
        _ => repr_mismatch("comparison of"),
    }
}

/// A numeric bridge as `num3` passes it: two same-repr operands into
/// a target of that repr.
type ArithOp<N> = fn(Reg<N>, Reg<N>, Reg<N>) -> Instruction;

/// A numeric bridge as `num3r` passes it: the same, plus the divisor's
/// constant when the walk proved one.
type ArithRhsOp<N> = fn(Reg<N>, Reg<N>, Reg<N>, Option<i64>) -> Instruction;

/// A comparison bridge as `cmp3` passes it: two same-repr operands
/// into a Bool.
type CmpOp<T> = fn(Reg<Bool>, Reg<T>, Reg<T>) -> Instruction;

impl IrLowerer<'_> {
    pub(super) fn pack_any(&mut self, v: AnyReg) -> Result<AnyReg, LowerError> {
        if matches!(v, AnyReg::Any(_)) {
            return Ok(v);
        }
        let target = self.next_reg();
        self.emit(mint::any_pack(Reg::new(target), v));
        Ok(AnyReg::Any(Reg::new(target)))
    }

    pub(super) fn num3<N: NumRepr>(
        &mut self,
        op: ArithOp<N>,
        target: crate::ir::RegId,
        l: Reg<N>,
        r: Reg<N>,
    ) {
        self.emit(op(Reg::new(target), l, r));
    }

    pub(super) fn num3r<N: NumRepr>(
        &mut self,
        op: ArithRhsOp<N>,
        target: crate::ir::RegId,
        l: Reg<N>,
        r: Reg<N>,
        rhs_const: Option<i64>,
    ) {
        self.emit(op(Reg::new(target), l, r, rhs_const));
    }

    pub(super) fn neg1<N: NumRepr>(&mut self, target: crate::ir::RegId, source: Reg<N>) {
        self.emit(mint::neg(Reg::new(target), source));
    }

    pub(super) fn cmp3<T: CmpRepr>(
        &mut self,
        op: CmpOp<T>,
        target: crate::ir::RegId,
        l: Reg<T>,
        r: Reg<T>,
    ) {
        self.emit(op(Reg::new(target), l, r));
    }

    pub(super) fn emit_move_into(&mut self, target: crate::ir::RegId, source: AnyReg) -> AnyReg {
        self.emit(mint::r#move(target, source));
        source.at(target)
    }

    pub(super) fn table_get(
        &mut self,
        target: crate::ir::RegId,
        table: Reg<Ptr>,
        index: TableKey,
        elem: &Ty,
    ) -> AnyReg {
        let out = match CellTy::of(elem) {
            CellTy::Int => self.get::<Int>(target, table, index),
            CellTy::Float => self.get::<Float>(target, table, index),
            CellTy::Bool => self.get::<Bool>(target, table, index),
            CellTy::Ptr => self.get::<Ptr>(target, table, index),
            CellTy::Byte => self.get::<Byte>(target, table, index),
            CellTy::Any => self.get::<crate::ir::Any>(target, table, index),
        };
        string_repr(elem, out)
    }

    fn get<E: CellRepr>(
        &mut self,
        target: crate::ir::RegId,
        table: Reg<Ptr>,
        index: TableKey,
    ) -> AnyReg {
        self.emit(mint::table_get::<E>(Reg::new(target), table, index));
        E::any(Reg::new(target))
    }

    /// [fast-lane] One reserve seam, raw or widened. The widened form
    /// hands the bound and the offset to the runtime separately: the
    /// sum is the runtime's checked add, so an overflowing widening
    /// aborts loud instead of skipping the reserve the fast stores
    /// trust.
    pub(super) fn emit_table_reserve(
        &mut self,
        table: Reg<Ptr>,
        bound: Reg<Int>,
        offset: Option<Reg<Int>>,
    ) {
        match offset {
            Some(offset) => self.emit(mint::table_reserve_widened(table, bound, offset)),
            None => self.emit(mint::table_reserve(table, bound)),
        }
    }

    /// The one store, checked lane (law 3): the store family's one
    /// mint for its callers. The value is checked against the table's
    /// elem under the repr law, the attrs carry the ownership face the
    /// elem face decides, and the bridge mints. No site moves when a
    /// new attribute arrives — it is a field in `StoreAttrs`.
    pub(super) fn table_set(
        &mut self,
        table: Reg<Ptr>,
        index: TableKey,
        value: AnyReg,
        elem: &Ty,
    ) -> Result<(), LowerError> {
        let value = store_value(value, elem);
        let attrs = StoreAttrs::of(&value);
        self.emit(mint::table_set(table, index, value, attrs));
        Ok(())
    }

    /// [fast-lane] The one store, admitted-key lane. The same face law
    /// as `table_set`; `layout` is the walk's verdict and the
    /// continuation block is numbered here, before the mint, and
    /// becomes the current block after it (law 2's block order).
    pub(super) fn table_set_fast(
        &mut self,
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: AnyReg,
        elem: &Ty,
        layout: LayoutVerdict,
    ) -> Result<(), LowerError> {
        let value = store_value(value, elem);
        let attrs = StoreAttrs::of(&value);
        let cont = self.new_block();
        self.emit(mint::table_set_fast(
            table, index, value, attrs, layout, cont,
        ));
        self.terminate(Terminator::Jump(cont));
        self.current_block = cont;
        Ok(())
    }

    pub(super) fn promote_to_float(
        &mut self,
        reg: AnyReg,
        ty: &Ty,
    ) -> Result<Reg<Float>, LowerError> {
        if matches!(ty, Ty::Int) {
            let source = int_of(reg)?;
            let target = self.next_reg();
            self.emit(mint::sitofp(Reg::new(target), source));
            Ok(Reg::new(target))
        } else {
            float_of(reg)
        }
    }
}

/// [fast-lane] The lane one store takes — a decision, never a
/// condition somewhere else (law 5).
#[derive(Clone, Copy)]
pub(super) enum StoreLane {
    /// The admitted-key lane: the walk proved an envelope.
    Fast(FastProof),
    /// The checked lane: the runtime's own bounds and ownership.
    Checked,
}

/// [fast-lane] The evidence the walk minted for one fast store.
/// One variant per admission law — a new law is a new variant.
#[derive(Clone, Copy)]
pub(super) enum FastProof {
    /// The store's key lands at or after zero inside a reserve the
    /// loop minted: the pre-header reserve of an enclosing plan
    /// (`row_reserve == false`) or the row's own (`true`).
    ReserveEnvelope {
        loop_id: NodeId,
        row_reserve: bool,
        key: KeyShape,
    },
}

/// [fast-lane] The one reader of the walk's fast-store facts below
/// the walk (law 5).
/// [len-run] Proof-selected length strategy for a table site.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum LenWitness {
    /// `--len=reserve` default OR proven `prefix-run{1..n}` fill:
    /// the table uses `LenPolicy::Reserve` and keeps
    /// `StoreLane::Fast` raw GEPs untouched — the reserve border is
    /// the run's own span, so `#t` keeps the answer the program
    /// pinned.
    Stamp,
    /// Unproven table under `--len=run`: minted with
    /// `LenPolicy::RunBase0/1`; reserves skip border stamping, and
    /// the checked stores maintain the contiguous run border.
    Policy(LenPolicy),
}

/// [len-run] The one witness mint (seam 7's chokepoint): the surface's
/// len law decides, and under the run law the site's own proof keeps
/// the reserve contract only for a proven `prefix-run{1..n}` fill —
/// dense, one tight-envelope claim contiguous from physical 0 (the
/// entry lands at the base), no break, one writer group. The tight
/// envelope makes the reserve border the run's own span.
pub(super) fn choose_len(facts: &ShapeFacts, site: Option<usize>, surface: &Surface) -> LenWitness {
    if surface.len_mode() == LenMode::Reserve {
        return LenWitness::Stamp;
    }
    let policy = if surface.index_base() == 1 {
        LenPolicy::RunBase1
    } else {
        LenPolicy::RunBase0
    };
    let proven = (|| {
        let site = site?;
        if facts.layouts.get(site) != Some(&LayoutVerdict::Dense) {
            return None;
        }
        let name = facts.site_names.get(&site)?;
        let proof = facts.fill_proofs.get(name)?;
        proof.is_prefix_run().then_some(())
    })();
    if proven.is_some() {
        LenWitness::Stamp
    } else {
        LenWitness::Policy(policy)
    }
}

pub(super) fn choose_store_lane(facts: &ShapeFacts, stmt: NodeId, target: LenPolicy) -> StoreLane {
    match facts.fast_stores.get(&stmt) {
        Some(elig) => {
            // [len-run] An unproven table under the run law takes the
            // checked face: its stores must stamp the contiguous run
            // border, and the fast lane's raw GEP stamps nothing. The
            // target's live policy is the witness's policy — the same
            // mint the creation site chose.
            if matches!(target, LenPolicy::RunBase0 | LenPolicy::RunBase1) {
                return StoreLane::Checked;
            }
            match elig.key {
                // No wildcard: a new key shape the walk learns fails
                // here until it justifies itself or takes `Checked`.
                KeyShape::Guard | KeyShape::GuardOffset(_) => {
                    StoreLane::Fast(FastProof::ReserveEnvelope {
                        loop_id: elig.loop_id,
                        row_reserve: elig.row_reserve,
                        key: elig.key,
                    })
                }
            }
        }
        None => StoreLane::Checked,
    }
}

/// The store family's value under the repr law: the register's face
/// is the cell repr the table's elem stores through. The `Str` face
/// is the `Ptr` repr, so a string register stores into a `Ty::Str`
/// lane exactly as a pointer does; everything else is its own repr.
fn store_value(value: AnyReg, elem: &Ty) -> TypedReg {
    if CellTy::of_reg(value) != CellTy::of(elem) {
        panic!(
            "a stored value's repr disagrees with the table's \\
             element type — the bridge faces agree with the \\
             recorded elem by construction"
        );
    }
    TypedReg {
        reg: value,
        ty: elem.clone(),
    }
}
