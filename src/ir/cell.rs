//! The IR cell families — mirror ir.rs lines 247-1026, verbatim.
use super::reg::{
    Any, AnyReg, BlockId, Bool, Byte, Float, Int, Ptr, Reg, RegId, RegKind, Repr, Str, StrKey,
};
use crate::shape::Ty;

pub fn repr_of(ty: &Ty) -> RegKind {
    match ty {
        Ty::Int => RegKind::Int,
        Ty::Flt => RegKind::Float,
        Ty::Bool => RegKind::Bool,
        Ty::Any => RegKind::Any,
        Ty::Str | Ty::Tbl(_) | Ty::Unknown(_) => RegKind::Ptr,
        Ty::Ffi | Ty::FfiLib | Ty::Async => RegKind::Ptr,
        Ty::Closure(_) => RegKind::Ptr,
        Ty::Pending | Ty::Conflict => unreachable!("flow state never rides the artifact path"),
    }
}

#[derive(Debug, Clone, Copy)]
pub enum CellVal {
    Int(Reg<Int>),
    Float(Reg<Float>),
    Bool(Reg<Bool>),
    Ptr(Reg<Ptr>),
    Byte(Reg<Byte>),
    Any(Reg<Any>),
}

#[derive(Debug, Clone, Copy)]
pub enum PackRegs {
    Int(Reg<Int>),
    Float(Reg<Float>),
    Bool(Reg<Bool>),
    Str(Reg<Str>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CellTy {
    Int,
    Float,
    Bool,
    Ptr,
    Byte,
    Any,
}

impl CellTy {
    pub fn of(ty: &Ty) -> Self {
        match ty {
            Ty::Int => CellTy::Int,
            Ty::Flt => CellTy::Float,
            Ty::Bool => CellTy::Bool,
            Ty::Any => CellTy::Any,
            Ty::Str | Ty::Tbl(_) => CellTy::Ptr,
            Ty::Ffi | Ty::FfiLib | Ty::Async | Ty::Unknown(_) => CellTy::Byte,
            Ty::Closure(_) => CellTy::Ptr,
            Ty::Pending | Ty::Conflict => unreachable!("flow state never rides the artifact path"),
        }
    }
}

#[derive(Debug, Clone)]
pub enum MoveRegs {
    Int {
        target: Reg<Int>,
        source: Reg<Int>,
    },
    Float {
        target: Reg<Float>,
        source: Reg<Float>,
    },
    Bool {
        target: Reg<Bool>,
        source: Reg<Bool>,
    },
    Str {
        target: Reg<Str>,
        source: Reg<Str>,
    },
    Ptr {
        target: Reg<Ptr>,
        source: Reg<Ptr>,
    },
    Byte {
        target: Reg<Byte>,
        source: Reg<Byte>,
    },
    Any {
        target: Reg<Any>,
        source: Reg<Any>,
    },
}

#[derive(Debug, Clone, Copy)]
pub enum TableKey {
    Int(Reg<Int>),
    Str(Reg<StrKey>),
}

impl TableKey {
    pub fn id(&self) -> RegId {
        match self {
            TableKey::Int(r) => r.id,
            TableKey::Str(r) => r.id,
        }
    }
}

#[derive(Debug, Clone)]
pub enum CellGet {
    Int {
        target: Reg<Int>,
        table: Reg<Ptr>,
        index: TableKey,
    },
    Float {
        target: Reg<Float>,
        table: Reg<Ptr>,
        index: TableKey,
    },
    Bool {
        target: Reg<Bool>,
        table: Reg<Ptr>,
        index: TableKey,
    },
    Ptr {
        target: Reg<Ptr>,
        table: Reg<Ptr>,
        index: TableKey,
    },
    Byte {
        target: Reg<Byte>,
        table: Reg<Ptr>,
        index: TableKey,
    },
    Any {
        target: Reg<Any>,
        table: Reg<Ptr>,
        index: TableKey,
    },
}

#[derive(Debug, Clone)]
pub enum CellSet {
    Int {
        table: Reg<Ptr>,
        index: TableKey,
        value: Reg<Int>,
    },
    Float {
        table: Reg<Ptr>,
        index: TableKey,
        value: Reg<Float>,
    },
    Bool {
        table: Reg<Ptr>,
        index: TableKey,
        value: Reg<Bool>,
    },
    /// A store of an owned row: the elem face is `Tbl`, and the static
    /// pass has already moved the child into this store's hands. The
    /// runtime's row symbol reclaims the child when the store is
    /// refused (a negative key).
    Row {
        table: Reg<Ptr>,
        index: TableKey,
        value: Reg<Ptr>,
    },
    /// A store of a pooled handle — an interned string or a closure's
    /// creation env. The destination never owns the cell, so a refused
    /// store drops it.
    Handle {
        table: Reg<Ptr>,
        index: TableKey,
        value: Reg<Ptr>,
    },
    Byte {
        table: Reg<Ptr>,
        index: TableKey,
        value: Reg<Byte>,
    },
    Any {
        table: Reg<Ptr>,
        index: TableKey,
        value: Reg<Any>,
    },
}

#[derive(Debug, Clone)]
pub enum CellSetFast {
    Int {
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Int>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    },
    Float {
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Float>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    },
    Bool {
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Bool>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    },
    /// The fast twin of `CellSet::Row`: an owned-row store whose key
    /// the admission gate proved lands at or after zero.
    Row {
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Ptr>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    },
    /// The fast twin of `CellSet::Handle`: a pooled handle the
    /// destination never owns.
    Handle {
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Ptr>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    },
    Byte {
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Byte>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    },
    Any {
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Any>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    },
}

impl CellSetFast {
    pub fn cont(&self) -> BlockId {
        match self {
            CellSetFast::Int { cont, .. }
            | CellSetFast::Float { cont, .. }
            | CellSetFast::Bool { cont, .. }
            | CellSetFast::Row { cont, .. }
            | CellSetFast::Handle { cont, .. }
            | CellSetFast::Byte { cont, .. }
            | CellSetFast::Any { cont, .. } => *cont,
        }
    }
}

#[derive(Debug, Clone)]
pub enum NumRegs {
    Int {
        target: Reg<Int>,
        left: Reg<Int>,
        right: Reg<Int>,
    },
    Float {
        target: Reg<Float>,
        left: Reg<Float>,
        right: Reg<Float>,
    },
}

#[derive(Debug, Clone)]
pub enum NumRegsRhs {
    Int {
        target: Reg<Int>,
        left: Reg<Int>,
        right: Reg<Int>,
        rhs_const: Option<i64>,
    },
    Float {
        target: Reg<Float>,
        left: Reg<Float>,
        right: Reg<Float>,
        rhs_const: Option<i64>,
    },
}

#[derive(Debug, Clone)]
pub enum UnaryNum {
    Int {
        target: Reg<Int>,
        source: Reg<Int>,
    },
    Float {
        target: Reg<Float>,
        source: Reg<Float>,
    },
}

#[derive(Debug, Clone)]
pub enum CmpRegs {
    Int {
        target: Reg<Bool>,
        left: Reg<Int>,
        right: Reg<Int>,
    },
    Float {
        target: Reg<Bool>,
        left: Reg<Float>,
        right: Reg<Float>,
    },
    Bool {
        target: Reg<Bool>,
        left: Reg<Bool>,
        right: Reg<Bool>,
    },
    Str {
        target: Reg<Bool>,
        left: Reg<Str>,
        right: Reg<Str>,
    },
    Ptr {
        target: Reg<Bool>,
        left: Reg<Ptr>,
        right: Reg<Ptr>,
    },
    Any {
        target: Reg<Bool>,
        left: Reg<Any>,
        right: Reg<Any>,
    },
}

#[derive(Debug, Clone)]
pub enum PhiRegs {
    Int {
        target: Reg<Int>,
        args: Vec<(BlockId, Reg<Int>)>,
    },
    Float {
        target: Reg<Float>,
        args: Vec<(BlockId, Reg<Float>)>,
    },
    Bool {
        target: Reg<Bool>,
        args: Vec<(BlockId, Reg<Bool>)>,
    },
    Ptr {
        target: Reg<Ptr>,
        args: Vec<(BlockId, Reg<Ptr>)>,
    },
    Any {
        target: Reg<Any>,
        args: Vec<(BlockId, Reg<Any>)>,
    },
}

impl PhiRegs {
    pub fn target_id(&self) -> RegId {
        match self {
            PhiRegs::Int { target, .. } => target.id,
            PhiRegs::Float { target, .. } => target.id,
            PhiRegs::Bool { target, .. } => target.id,
            PhiRegs::Ptr { target, .. } => target.id,
            PhiRegs::Any { target, .. } => target.id,
        }
    }

    pub fn arg_blocks(&self) -> Vec<BlockId> {
        fn blocks<R: Repr>(args: &[(BlockId, Reg<R>)]) -> Vec<BlockId> {
            args.iter().map(|(b, _)| *b).collect()
        }
        match self {
            PhiRegs::Int { args, .. } => blocks(args),
            PhiRegs::Float { args, .. } => blocks(args),
            PhiRegs::Bool { args, .. } => blocks(args),
            PhiRegs::Ptr { args, .. } => blocks(args),
            PhiRegs::Any { args, .. } => blocks(args),
        }
    }
}

pub trait NumRepr: Repr {
    fn num3(target: Reg<Self>, left: Reg<Self>, right: Reg<Self>) -> NumRegs;
    fn num3r(
        target: Reg<Self>,
        left: Reg<Self>,
        right: Reg<Self>,
        rhs_const: Option<i64>,
    ) -> NumRegsRhs;
    fn num2(target: Reg<Self>, source: Reg<Self>) -> UnaryNum;
}

impl NumRepr for Int {
    fn num3(target: Reg<Self>, left: Reg<Self>, right: Reg<Self>) -> NumRegs {
        NumRegs::Int {
            target,
            left,
            right,
        }
    }
    fn num3r(
        target: Reg<Self>,
        left: Reg<Self>,
        right: Reg<Self>,
        rhs_const: Option<i64>,
    ) -> NumRegsRhs {
        NumRegsRhs::Int {
            target,
            left,
            right,
            rhs_const,
        }
    }
    fn num2(target: Reg<Self>, source: Reg<Self>) -> UnaryNum {
        UnaryNum::Int { target, source }
    }
}

impl NumRepr for Float {
    fn num3(target: Reg<Self>, left: Reg<Self>, right: Reg<Self>) -> NumRegs {
        NumRegs::Float {
            target,
            left,
            right,
        }
    }
    fn num3r(
        target: Reg<Self>,
        left: Reg<Self>,
        right: Reg<Self>,
        rhs_const: Option<i64>,
    ) -> NumRegsRhs {
        NumRegsRhs::Float {
            target,
            left,
            right,
            rhs_const,
        }
    }
    fn num2(target: Reg<Self>, source: Reg<Self>) -> UnaryNum {
        UnaryNum::Float { target, source }
    }
}

pub trait CellRepr: Repr {
    const TAG: CellTy;
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet;
    fn set(table: Reg<Ptr>, index: TableKey, value: Reg<Self>) -> CellSet;
    fn set_fast(
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Self>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    ) -> CellSetFast;
}

impl CellRepr for Int {
    const TAG: CellTy = CellTy::Int;
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Int {
            target,
            table,
            index,
        }
    }
    fn set(table: Reg<Ptr>, index: TableKey, value: Reg<Self>) -> CellSet {
        CellSet::Int {
            table,
            index,
            value,
        }
    }
    fn set_fast(
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Self>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    ) -> CellSetFast {
        CellSetFast::Int {
            table,
            index,
            value,
            layout,
            cont,
        }
    }
}

impl CellRepr for Float {
    const TAG: CellTy = CellTy::Float;
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Float {
            target,
            table,
            index,
        }
    }
    fn set(table: Reg<Ptr>, index: TableKey, value: Reg<Self>) -> CellSet {
        CellSet::Float {
            table,
            index,
            value,
        }
    }
    fn set_fast(
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Self>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    ) -> CellSetFast {
        CellSetFast::Float {
            table,
            index,
            value,
            layout,
            cont,
        }
    }
}

impl CellRepr for Bool {
    const TAG: CellTy = CellTy::Bool;
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Bool {
            target,
            table,
            index,
        }
    }
    fn set(table: Reg<Ptr>, index: TableKey, value: Reg<Self>) -> CellSet {
        CellSet::Bool {
            table,
            index,
            value,
        }
    }
    fn set_fast(
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Self>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    ) -> CellSetFast {
        CellSetFast::Bool {
            table,
            index,
            value,
            layout,
            cont,
        }
    }
}

impl CellRepr for Ptr {
    const TAG: CellTy = CellTy::Ptr;
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Ptr {
            target,
            table,
            index,
        }
    }
    fn set(_table: Reg<Ptr>, _index: TableKey, _value: Reg<Self>) -> CellSet {
        unreachable!(
            "a Ptr store's ownership face is named at the mint — \
             bridges::set splits the repr into Row and Handle by the \
             elem face"
        )
    }
    fn set_fast(
        _table: Reg<Ptr>,
        _index: Reg<Int>,
        _value: Reg<Self>,
        _layout: crate::shape::LayoutVerdict,
        _cont: BlockId,
    ) -> CellSetFast {
        unreachable!(
            "a Ptr fast store's ownership face is named at the mint — \
             bridges::set_fast splits the repr into Row and Handle by \
             the elem face"
        )
    }
}

impl CellRepr for Byte {
    const TAG: CellTy = CellTy::Byte;
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Byte {
            target,
            table,
            index,
        }
    }
    fn set(table: Reg<Ptr>, index: TableKey, value: Reg<Self>) -> CellSet {
        CellSet::Byte {
            table,
            index,
            value,
        }
    }
    fn set_fast(
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Self>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    ) -> CellSetFast {
        CellSetFast::Byte {
            table,
            index,
            value,
            layout,
            cont,
        }
    }
}

impl CellRepr for Any {
    const TAG: CellTy = CellTy::Any;
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Any {
            target,
            table,
            index,
        }
    }
    fn set(table: Reg<Ptr>, index: TableKey, value: Reg<Self>) -> CellSet {
        CellSet::Any {
            table,
            index,
            value,
        }
    }
    fn set_fast(
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: Reg<Self>,
        layout: crate::shape::LayoutVerdict,
        cont: BlockId,
    ) -> CellSetFast {
        CellSetFast::Any {
            table,
            index,
            value,
            layout,
            cont,
        }
    }
}

pub trait CmpRepr: Repr {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs;
}

impl CmpRepr for Int {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Int {
            target,
            left,
            right,
        }
    }
}

impl CmpRepr for Float {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Float {
            target,
            left,
            right,
        }
    }
}

impl CmpRepr for Bool {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Bool {
            target,
            left,
            right,
        }
    }
}

impl CmpRepr for Str {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Str {
            target,
            left,
            right,
        }
    }
}

impl CmpRepr for Ptr {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Ptr {
            target,
            left,
            right,
        }
    }
}

impl CmpRepr for Any {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Any {
            target,
            left,
            right,
        }
    }
}

pub trait PhiRepr: Repr {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs;
    fn of(reg: AnyReg) -> Option<Reg<Self>>;
}

impl PhiRepr for Int {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs {
        PhiRegs::Int { target, args }
    }
    fn of(reg: AnyReg) -> Option<Reg<Self>> {
        match reg {
            AnyReg::Int(r) => Some(r),
            _ => None,
        }
    }
}

impl PhiRepr for Float {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs {
        PhiRegs::Float { target, args }
    }
    fn of(reg: AnyReg) -> Option<Reg<Self>> {
        match reg {
            AnyReg::Float(r) => Some(r),
            _ => None,
        }
    }
}

impl PhiRepr for Bool {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs {
        PhiRegs::Bool { target, args }
    }
    fn of(reg: AnyReg) -> Option<Reg<Self>> {
        match reg {
            AnyReg::Bool(r) => Some(r),
            _ => None,
        }
    }
}

impl PhiRepr for Ptr {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs {
        PhiRegs::Ptr { target, args }
    }
    fn of(reg: AnyReg) -> Option<Reg<Self>> {
        match reg {
            AnyReg::Ptr(r) => Some(r),
            AnyReg::Str(r) => Some(Reg::new(r.id)),
            _ => None,
        }
    }
}

impl PhiRepr for Any {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs {
        PhiRegs::Any { target, args }
    }
    fn of(reg: AnyReg) -> Option<Reg<Self>> {
        match reg {
            AnyReg::Any(r) => Some(r),
            _ => None,
        }
    }
}
