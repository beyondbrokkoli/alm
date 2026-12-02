//! The IR instructions — mirror ir.rs lines 1028-1240.
//!
//! 7.4 split an instruction in two faces (law 4, `L7_DESIGN.md`
//! §4). `Instr` is the shape — every field public, every pattern
//! legal — and the only thing a reader matches (`Instruction::view`
//! hands it out). `Instruction` is the program's instruction: the same
//! shape behind a private field, so no code outside `bridges` builds
//! one or writes into one. Rust gives an enum no private fields (a
//! variant's fields share the enum's visibility — E0449 forbids the
//! qualifier), which is why the seal is a newtype and not a visibility
//! keyword; the cures' mechanism, `LOG.md` → 7.4 Discovered.
//!
//! The store family is one store each (law 3): `TableSet { table, key,
//! value: TypedReg, attrs }` and its fast twin carry the element type
//! on the value — the seven `CellSet` variants and the seven
//! `CellSetFast` variants they replace are gone. `CellGet` keeps its
//! six: P1 is the store family only.
use super::cell::{
    CellGet, CmpRegs, MoveRegs, NumRegs, NumRegsRhs, PackRegs, PhiRegs, StoreAttrs, TableKey,
    UnaryNum,
};
use super::reg::{Any, BlockId, Bool, Float, Int, Ptr, Reg, RegId, RegKind, Str, StrKey, TypedReg};
use crate::shape::{LayoutVerdict, Ty};

pub mod bridges;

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

/// An instruction's shape — the read face. A reader matches
/// `instr.view()`; every field is public and every pattern is legal.
/// Building an `Instr` is anyone's right and buys nothing: only
/// `bridges` can make it an `Instruction`, and only an `Instruction`
/// enters a program.
#[derive(Debug, Clone)]
pub enum Instr {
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
        /// The minted flags byte — `NewFlags` assembled it at the one
        /// bridge, and `alm_tbl_new` reads it as is (law 6).
        flags: u8,
    },
    /// [len-run] The ctor's positional stamp: under the run law the
    /// border is the contiguous prefix, and a ctor's positional entries
    /// are that prefix's opening length. One additive face — no `_b`
    /// store twins, no `_ns` reserve twins (the reserves skip stamping
    /// in the runtime's own policy arm).
    TableBorderSet {
        target: Reg<Ptr>,
        count: i64,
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
    /// The one store on the admitted-key lane. `layout` and `cont` are
    /// the lane's own facts: the layout the walk proved, and the
    /// continuation block the store's block jumps to — the fast
    /// lane's terminator exception, in the dump and the projection
    /// alike.
    TableSetFast {
        table: Reg<Ptr>,
        key: Reg<Int>,
        value: TypedReg,
        attrs: StoreAttrs,
        layout: LayoutVerdict,
        cont: BlockId,
    },
    /// The one store, checked lane (law 3): a register, the lattice
    /// type it stores as, and the attributes the mint decided — the
    /// ownership face among them, so the refuse path trusts the attr,
    /// never the destination's header bit.
    TableSet {
        table: Reg<Ptr>,
        key: TableKey,
        value: TypedReg,
        attrs: StoreAttrs,
    },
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

/// The program's instruction: an `Instr` behind a private field (law
/// 4 — bridges are the only mint). The field is this module's, so the
/// only writer is `bridges`, its child; everywhere else an
/// `Instruction` is read through [`Instruction::view`] and never
/// built — the FFI lane's hand-made reserve cannot compile.
#[derive(Debug, Clone)]
pub struct Instruction(Instr);

impl Instruction {
    /// The instruction's shape, for matching. Read-only: the one
    /// write a minted instruction takes is a phi's back edge
    /// (`bridges::phi_push`).
    pub fn view(&self) -> &Instr {
        &self.0
    }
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
