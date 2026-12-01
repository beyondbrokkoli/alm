//! The IR instructions — mirror ir.rs lines 1028-1240, verbatim.
use super::cell::{
    CellGet, CellSet, CellSetFast, CmpRegs, MoveRegs, NumRegs, NumRegsRhs, PackRegs, PhiRegs,
    UnaryNum,
};
use super::reg::BlockId;
use super::reg::{Any, Bool, Float, Int, Ptr, Reg, RegId, RegKind, Str, StrKey};
use crate::shape::Ty;

#[derive(Debug, Clone)]
pub enum Terminator {
    Jump(BlockId),
    Branch {
        cond: Reg<Bool>,
        true_block: BlockId,
        false_block: BlockId,
    },
    Halt,
    Return(Reg<Ptr>),
}

#[derive(Debug, Clone)]
pub enum Instruction {
    LoadInt {
        target: Reg<Int>,
        val: i64,
    },
    StrKey {
        target: Reg<StrKey>,
        s: Reg<Str>,
    },
    StrKeyConst {
        target: Reg<StrKey>,
        val: i64,
    },
    LoadFloat {
        target: Reg<Float>,
        val: f64,
    },
    LoadBool {
        target: Reg<Bool>,
        val: bool,
    },
    LoadAnyZero {
        target: Reg<Any>,
    },
    LoadString {
        target: Reg<Str>,
        val: String,
    },
    StrLen {
        target: Reg<Int>,
        s: Reg<Str>,
    },
    /// String concatenation: interns `l ++ r` through the pool and
    /// yields the pooled handle. The result is pointer-identical to
    /// any literal with the same bytes — same intern discipline as
    /// every other string the runtime mints.
    StrConcat {
        target: Reg<Str>,
        l: Reg<Str>,
        r: Reg<Str>,
    },
    /// `assert`'s fail path: trap through the runtime carrying the
    /// interned message (a null reg means no message was given — the
    /// runtime raises its default). A false condition never runs past
    /// this instruction.
    AssertGuard {
        cond: Reg<Bool>,
        msg: Reg<Str>,
    },
    /// `error`'s unconditional raise: the runtime trap carrying the
    /// interned message. Code after it is dead by construction.
    ErrorRaise {
        msg: Reg<Str>,
    },
    /// `tonumber`'s runtime half: parse the pooled digits into an
    /// Int. Non-digit bytes are a fatal trap — a literal non-digit is
    /// the checker's named rejection, this is the same law at runtime.
    StrToNumber {
        target: Reg<Int>,
        s: Reg<Str>,
    },
    AnyLen {
        target: Reg<Int>,
        source: Reg<Any>,
    },
    TableLen {
        target: Reg<Int>,
        table: Reg<Ptr>,
    },
    AnyPack {
        target: Reg<Any>,
        source: PackRegs,
    },
    LoadNull {
        target: Reg<Ptr>,
    },
    BindArgs {
        target: Reg<Ptr>,
    },
    Move(MoveRegs),

    TableNew {
        target: Reg<Ptr>,
        elem: Ty,
        flags: u8,
    },
    TableGet(CellGet),
    TableReserve {
        table: Reg<Ptr>,
        bound: Reg<Int>,
    },
    /// The widened pre-header reserve: the runtime computes
    /// `bound + offset` as a checked sum. The fast stores downstream
    /// trust the reserve blindly (raw GEP, no bounds check), so an
    /// overflowing widening is a loud fatal, never a silent skip.
    TableReserveWidened {
        table: Reg<Ptr>,
        bound: Reg<Int>,
        offset: Reg<Int>,
    },
    TableSetFast(CellSetFast),
    TableSet(CellSet),
    TableFree {
        table: Reg<Ptr>,
    },
    TableFreeExcept {
        table: Reg<Ptr>,
        keeps: Vec<Reg<Ptr>>,
    },

    SysAllocCount {
        target: Reg<Int>,
    },

    SysExecCount {
        target: Reg<Int>,
    },

    AsyncCreate {
        target: Reg<Int>,
        lib: Reg<Ptr>,
    },
    AsyncResume {
        target: Reg<Int>,
        handle: Reg<Int>,
        args: Reg<Ptr>,
    },
    AsyncYield {
        target: Reg<Int>,
        value: Reg<Int>,
    },
    AsyncStatus {
        target: Reg<Str>,
        handle: Reg<Int>,
    },
    AsyncClose {
        target: Reg<Int>,
        handle: Reg<Int>,
    },

    FfiLoad {
        target: Reg<Ptr>,
        path: Reg<Ptr>,
    },
    FfiArgKind {
        target: Reg<Int>,
        lib: Reg<Ptr>,
    },
    FfiCall {
        lib: Reg<Ptr>,
        sym: String,
        arg: Reg<Ptr>,
    },

    Add(NumRegs),
    Sub(NumRegs),
    Mul(NumRegs),
    Sitofp {
        target: Reg<Float>,
        source: Reg<Int>,
    },
    Div {
        target: Reg<Float>,
        left: Reg<Float>,
        right: Reg<Float>,
    },
    IntDiv(NumRegsRhs),
    Mod(NumRegsRhs),
    Neg(UnaryNum),
    Less(CmpRegs),
    Leq(CmpRegs),
    Geq(CmpRegs),
    Eq(CmpRegs),
    Not {
        target: Reg<Bool>,
        source: Reg<Bool>,
    },

    Phi(PhiRegs),

    Print {
        operands: Vec<(RegId, Ty)>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct SourceLoc {
    pub line: u32,
    pub col: u32,
}

#[derive(Debug, Clone)]
pub struct DbgBind {
    pub after: usize,
    pub name: String,
    pub reg: RegId,
    pub kind: RegKind,
    pub loc: Option<SourceLoc>,
    pub param: Option<u32>,
}
