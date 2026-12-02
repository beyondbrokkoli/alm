//! The bridges — the only mint (law 4, `L7_DESIGN.md` §4). Every
//! `Instruction` a program holds is built here, one function per
//! instruction family; the lowerer emits what a bridge returns and
//! writes no instruction of its own. A new instruction family is a new
//! bridge function.
//!
//! Three rules hold the seal, and each is checked by the compiler:
//!
//! - **A bridge speaks in registers**, never in a payload enum: the
//!   typed face of a `Reg<Int>` picks the `NumRegs` variant, a
//!   `TypedReg` carries the store's element. A payload built outside
//!   `ir` is inert — no bridge takes one — so it can never become an
//!   instruction.
//! - **The byte and the face are decided here** (laws 3 and 6):
//!   `table_new` assembles the flags byte from `NewFlags`, and the
//!   store takes the `StoreAttrs` the mint computed
//!   (`StoreAttrs::of`) so the refuse path trusts the attribute.
//! - **One write after a mint** exists — a loop header's phi gaining
//!   its back edge (`phi_push`). It appends an argument to a phi and
//!   changes nothing else; there is no view that writes.
//!
//! Mint order (law 2) is the caller's: a bridge allocates nothing,
//! numbers nothing and emits nothing. It returns one instruction for
//! the `emit` chokepoint to record.
use super::{Instr, Instruction};
use crate::abi::{LenPolicy, TABLE_FLAG_BASE1, TABLE_FLAG_LEN_RUN};
use crate::ir::cell::{
    CellRepr, CmpRepr, MoveRegs, NewFlags, NumRepr, PackRegs, PhiRegs, PhiRepr, StoreAttrs,
    TableKey,
};
use crate::ir::reg::{
    Any, AnyReg, BlockId, Bool, Float, Int, Ptr, Reg, RegId, RegKind, Str, StrKey, TypedReg,
};
use crate::shape::{LayoutVerdict, Ty};

/// The repr law's failure: a bridge face and a recorded type disagree
/// — impossible by construction, loud the day it is not.
fn repr_mismatch(where_: &str) -> ! {
    panic!(
        "{where_} received a different repr — the bridge faces and the \
         recorded elem types agree by construction (the repr law)"
    )
}

// —— Loads and literals ————————————————————————————————————————————————

pub fn load_int(target: Reg<Int>, val: i64) -> Instruction {
    Instruction(Instr::LoadInt { target, val })
}

pub fn load_float(target: Reg<Float>, val: f64) -> Instruction {
    Instruction(Instr::LoadFloat { target, val })
}

pub fn load_bool(target: Reg<Bool>, val: bool) -> Instruction {
    Instruction(Instr::LoadBool { target, val })
}

/// The dynamic cell's zero: the packed form of `0`.
pub fn load_any_zero(target: Reg<Any>) -> Instruction {
    Instruction(Instr::LoadAnyZero { target })
}

/// The null pointer — also the dump's "absent message" register.
pub fn load_null(target: Reg<Ptr>) -> Instruction {
    Instruction(Instr::LoadNull { target })
}

/// A string literal: the runtime interns `val` and yields the handle.
pub fn load_string(target: Reg<Str>, val: String) -> Instruction {
    Instruction(Instr::LoadString { target, val })
}

pub fn str_key(target: Reg<StrKey>, s: Reg<Str>) -> Instruction {
    Instruction(Instr::StrKey { target, s })
}

pub fn str_key_const(target: Reg<StrKey>, val: i64) -> Instruction {
    Instruction(Instr::StrKeyConst { target, val })
}

pub fn str_len(target: Reg<Int>, s: Reg<Str>) -> Instruction {
    Instruction(Instr::StrLen { target, s })
}

pub fn str_concat(target: Reg<Str>, l: Reg<Str>, r: Reg<Str>) -> Instruction {
    Instruction(Instr::StrConcat { target, l, r })
}

pub fn str_to_number(target: Reg<Int>, s: Reg<Str>) -> Instruction {
    Instruction(Instr::StrToNumber { target, s })
}

pub fn any_len(target: Reg<Int>, source: Reg<Any>) -> Instruction {
    Instruction(Instr::AnyLen { target, source })
}

pub fn table_len(target: Reg<Int>, table: Reg<Ptr>) -> Instruction {
    Instruction(Instr::TableLen { target, table })
}

/// A scalar packed into a dynamic cell. A table value never packs — a
/// dynamic cell holds scalars.
pub fn any_pack(target: Reg<Any>, source: AnyReg) -> Instruction {
    let source = match source {
        AnyReg::Int(r) => PackRegs::Int(r),
        AnyReg::Float(r) => PackRegs::Float(r),
        AnyReg::Bool(r) => PackRegs::Bool(r),
        AnyReg::Str(r) => PackRegs::Str(r),
        AnyReg::Ptr(_) | AnyReg::Byte(_) => {
            panic!(
                "a dynamic cell holds scalars — a table value cannot \
                 be packed into one"
            )
        }
        AnyReg::Any(_) => unreachable!("an Any register is already the packed form"),
    };
    Instruction(Instr::AnyPack { target, source })
}

pub fn bind_args(target: Reg<Ptr>) -> Instruction {
    Instruction(Instr::BindArgs { target })
}

/// `assert`'s fail path — the runtime trap carrying the message.
pub fn assert_guard(cond: Reg<Bool>, msg: Reg<Str>) -> Instruction {
    Instruction(Instr::AssertGuard { cond, msg })
}

/// `error`'s unconditional raise.
pub fn error_raise(msg: Reg<Str>) -> Instruction {
    Instruction(Instr::ErrorRaise { msg })
}

// —— Moves ——————————————————————————————————————————————————————————————

/// A move: the target takes the source's face (`AnyReg::at` names the
/// result register).
pub fn r#move(target: RegId, source: AnyReg) -> Instruction {
    let m = match source {
        AnyReg::Int(source) => MoveRegs::Int {
            target: Reg::new(target),
            source,
        },
        AnyReg::Float(source) => MoveRegs::Float {
            target: Reg::new(target),
            source,
        },
        AnyReg::Bool(source) => MoveRegs::Bool {
            target: Reg::new(target),
            source,
        },
        AnyReg::Str(source) => MoveRegs::Str {
            target: Reg::new(target),
            source,
        },
        AnyReg::Ptr(source) => MoveRegs::Ptr {
            target: Reg::new(target),
            source,
        },
        AnyReg::Byte(source) => MoveRegs::Byte {
            target: Reg::new(target),
            source,
        },
        AnyReg::Any(source) => MoveRegs::Any {
            target: Reg::new(target),
            source,
        },
    };
    Instruction(Instr::Move(m))
}

// —— Arithmetic and comparison ———————————————————————————————————————————

pub fn add<N: NumRepr>(target: Reg<N>, left: Reg<N>, right: Reg<N>) -> Instruction {
    Instruction(Instr::Add(N::num3(target, left, right)))
}

pub fn sub<N: NumRepr>(target: Reg<N>, left: Reg<N>, right: Reg<N>) -> Instruction {
    Instruction(Instr::Sub(N::num3(target, left, right)))
}

pub fn mul<N: NumRepr>(target: Reg<N>, left: Reg<N>, right: Reg<N>) -> Instruction {
    Instruction(Instr::Mul(N::num3(target, left, right)))
}

/// `target = sitofp source` — the Int promoted into the Float lane.
pub fn sitofp(target: Reg<Float>, source: Reg<Int>) -> Instruction {
    Instruction(Instr::Sitofp { target, source })
}

/// Float division: both operands are already in the Float lane.
pub fn div(target: Reg<Float>, left: Reg<Float>, right: Reg<Float>) -> Instruction {
    Instruction(Instr::Div {
        target,
        left,
        right,
    })
}

/// Integer division. `rhs_const` is the divisor when the walk proved
/// it a constant — the backend skips the zero guard for a non-zero
/// one; `Some(0)` stays, the trap it forces is behaviour.
pub fn int_div<N: NumRepr>(
    target: Reg<N>,
    left: Reg<N>,
    right: Reg<N>,
    rhs_const: Option<i64>,
) -> Instruction {
    Instruction(Instr::IntDiv(N::num3r(target, left, right, rhs_const)))
}

/// The remainder — `Mod`'s bridge (`mod` is Rust's keyword, hence the
/// raw identifier). Same `rhs_const` law as [`int_div`].
pub fn r#mod<N: NumRepr>(
    target: Reg<N>,
    left: Reg<N>,
    right: Reg<N>,
    rhs_const: Option<i64>,
) -> Instruction {
    Instruction(Instr::Mod(N::num3r(target, left, right, rhs_const)))
}

pub fn neg<N: NumRepr>(target: Reg<N>, source: Reg<N>) -> Instruction {
    Instruction(Instr::Neg(N::num2(target, source)))
}

pub fn less<T: CmpRepr>(target: Reg<Bool>, left: Reg<T>, right: Reg<T>) -> Instruction {
    Instruction(Instr::Less(T::cmp(target, left, right)))
}

pub fn leq<T: CmpRepr>(target: Reg<Bool>, left: Reg<T>, right: Reg<T>) -> Instruction {
    Instruction(Instr::Leq(T::cmp(target, left, right)))
}

pub fn geq<T: CmpRepr>(target: Reg<Bool>, left: Reg<T>, right: Reg<T>) -> Instruction {
    Instruction(Instr::Geq(T::cmp(target, left, right)))
}

pub fn eq<T: CmpRepr>(target: Reg<Bool>, left: Reg<T>, right: Reg<T>) -> Instruction {
    Instruction(Instr::Eq(T::cmp(target, left, right)))
}

pub fn not(target: Reg<Bool>, source: Reg<Bool>) -> Instruction {
    Instruction(Instr::Not { target, source })
}

// —— Joins ————————————————————————————————————————————————————————————————

/// A join's phi: `target` takes one incoming register per predecessor
/// block, in order, each narrowed to the join's repr.
pub fn phi(kind: RegKind, target: RegId, arms: Vec<(BlockId, AnyReg)>) -> Instruction {
    fn narrow<K: PhiRepr>(target: RegId, arms: Vec<(BlockId, AnyReg)>) -> PhiRegs {
        let mut typed = Vec::with_capacity(arms.len());
        for (block, reg) in arms {
            let reg = K::of(reg).unwrap_or_else(|| repr_mismatch("a join phi input position"));
            typed.push((block, reg));
        }
        K::phi(Reg::new(target), typed)
    }
    let phi = match kind {
        RegKind::Int => narrow::<Int>(target, arms),
        RegKind::Float => narrow::<Float>(target, arms),
        RegKind::Bool => narrow::<Bool>(target, arms),
        RegKind::Ptr => narrow::<Ptr>(target, arms),
        RegKind::Any => narrow::<Any>(target, arms),
    };
    Instruction(Instr::Phi(phi))
}

/// The one write a minted instruction takes: a loop header's phi
/// gains its back-edge argument — the edge's block is known only once
/// the body is lowered, so the phi is emitted with its forward edges
/// and the back edge is appended here. `instr` must be the phi for
/// `target`; the answer says whether it was, so a caller walking a
/// block stops at the first match. Nothing else about an instruction
/// moves: family, operands and every other argument stay the mint's.
pub fn phi_push(instr: &mut Instruction, target: RegId, block: BlockId, reg: AnyReg) -> bool {
    fn push<K: PhiRepr>(args: &mut Vec<(BlockId, Reg<K>)>, block: BlockId, reg: AnyReg) {
        let reg = K::of(reg).unwrap_or_else(|| repr_mismatch("a join phi input position"));
        args.push((block, reg));
    }
    let Instr::Phi(phi) = &mut instr.0 else {
        return false;
    };
    if phi.target_id() != target {
        return false;
    }
    match phi {
        PhiRegs::Int { args, .. } => push::<Int>(args, block, reg),
        PhiRegs::Float { args, .. } => push::<Float>(args, block, reg),
        PhiRegs::Bool { args, .. } => push::<Bool>(args, block, reg),
        PhiRegs::Ptr { args, .. } => push::<Ptr>(args, block, reg),
        PhiRegs::Any { args, .. } => push::<Any>(args, block, reg),
    }
    true
}

// —— Tables ———————————————————————————————————————————————————————————————

/// A table's birth. The flags byte is assembled here and nowhere else
/// (law 6): bit 7 is `contains_tables`, bit 0 is `sparse`. Bits 1–3
/// — the elem kind — are not the IR's to set: the backend ORs them in
/// from `elem`, and `alm_tbl_new` reads the whole byte once
/// (`M:rt.rs:255–258`). The census's seen bytes do not move.
pub fn table_new(target: Reg<Ptr>, elem: Ty, flags: NewFlags) -> Instruction {
    // [len-run] The policy rides the flags byte's free lane (bits 4-6);
    // under `LenPolicy::Reserve` the byte is untouched, so every
    // reserve-mode artifact stays byte-identical.
    let mut byte = ((flags.contains_tables as u8) << 7) | (flags.sparse as u8);
    byte |= match flags.len_policy {
        LenPolicy::Reserve => 0,
        LenPolicy::RunBase0 => TABLE_FLAG_LEN_RUN,
        LenPolicy::RunBase1 => TABLE_FLAG_LEN_RUN | TABLE_FLAG_BASE1,
    };
    Instruction(Instr::TableNew {
        target,
        elem,
        flags: byte,
    })
}

/// [len-run] The ctor's positional stamp — the one additive face the
/// run law needs for constructors with positional entries.
pub fn table_border_set(target: Reg<Ptr>, count: i64) -> Instruction {
    Instruction(Instr::TableBorderSet { target, count })
}

/// A checked load: the target register's repr names the lane.
pub fn table_get<E: CellRepr>(target: Reg<E>, table: Reg<Ptr>, key: TableKey) -> Instruction {
    Instruction(Instr::TableGet(E::get(target, table, key)))
}

/// The one store, checked lane (law 3). `attrs` is the mint's own
/// decision — `StoreAttrs::of` over the value: the refuse path trusts
/// the attribute, never the destination's header bit.
pub fn table_set(
    table: Reg<Ptr>,
    key: TableKey,
    value: TypedReg,
    attrs: StoreAttrs,
) -> Instruction {
    Instruction(Instr::TableSet {
        table,
        key,
        value,
        attrs,
    })
}

/// The one store on the admitted-key lane. `layout` and `cont` are
/// the lane's own facts; the caller numbers `cont` before it calls.
pub fn table_set_fast(
    table: Reg<Ptr>,
    key: Reg<Int>,
    value: TypedReg,
    attrs: StoreAttrs,
    layout: LayoutVerdict,
    cont: BlockId,
) -> Instruction {
    Instruction(Instr::TableSetFast {
        table,
        key,
        value,
        attrs,
        layout,
        cont,
    })
}

/// The reserve, raw form: the runtime grows `table` to hold `bound`.
/// Minted here and in [`table_reserve_widened`] only — the one seam
/// every lane goes through (`lowerer::bridges::emit_table_reserve`).
pub fn table_reserve(table: Reg<Ptr>, bound: Reg<Int>) -> Instruction {
    Instruction(Instr::TableReserve { table, bound })
}

/// The widened pre-header reserve: the bound and the offset reach the
/// runtime separately, and their checked sum is the reserve.
pub fn table_reserve_widened(table: Reg<Ptr>, bound: Reg<Int>, offset: Reg<Int>) -> Instruction {
    Instruction(Instr::TableReserveWidened {
        table,
        bound,
        offset,
    })
}

pub fn table_free(table: Reg<Ptr>) -> Instruction {
    Instruction(Instr::TableFree { table })
}

/// A free that keeps children alive — `keeps` in register order,
/// never empty (a plain free is the instruction for that).
pub fn table_free_except(table: Reg<Ptr>, keeps: Vec<Reg<Ptr>>) -> Instruction {
    Instruction(Instr::TableFreeExcept { table, keeps })
}

// —— Sys, coroutines, ffi ——————————————————————————————————————————————————

pub fn sys_alloc_count(target: Reg<Int>) -> Instruction {
    Instruction(Instr::SysAllocCount { target })
}

pub fn sys_exec_count(target: Reg<Int>) -> Instruction {
    Instruction(Instr::SysExecCount { target })
}

pub fn async_create(target: Reg<Int>, lib: Reg<Ptr>) -> Instruction {
    Instruction(Instr::AsyncCreate { target, lib })
}

pub fn async_resume(target: Reg<Int>, handle: Reg<Int>, args: Reg<Ptr>) -> Instruction {
    Instruction(Instr::AsyncResume {
        target,
        handle,
        args,
    })
}

pub fn async_yield(target: Reg<Int>, value: Reg<Int>) -> Instruction {
    Instruction(Instr::AsyncYield { target, value })
}

pub fn async_status(target: Reg<Str>, handle: Reg<Int>) -> Instruction {
    Instruction(Instr::AsyncStatus { target, handle })
}

pub fn async_close(target: Reg<Int>, handle: Reg<Int>) -> Instruction {
    Instruction(Instr::AsyncClose { target, handle })
}

pub fn ffi_load(target: Reg<Ptr>, path: Reg<Ptr>) -> Instruction {
    Instruction(Instr::FfiLoad { target, path })
}

pub fn ffi_arg_kind(target: Reg<Int>, lib: Reg<Ptr>) -> Instruction {
    Instruction(Instr::FfiArgKind { target, lib })
}

pub fn ffi_call(lib: Reg<Ptr>, sym: String, arg: Reg<Ptr>) -> Instruction {
    Instruction(Instr::FfiCall { lib, sym, arg })
}

// —— Print ————————————————————————————————————————————————————————————————

/// `print`'s one instruction: the operands in order, each with the
/// lattice type that names its runtime symbol.
pub fn print(operands: Vec<(RegId, Ty)>) -> Instruction {
    Instruction(Instr::Print { operands })
}
