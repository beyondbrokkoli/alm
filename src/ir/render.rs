//! The IR renderer — `IrProgram::render`, the text `--dump-ir` prints
//! and the IR goldens freeze (7.3). Law 8 (`L7_DESIGN.md` §4) governs
//! every line: the dump prints what an instruction *does* — family,
//! operand registers, element type, face, lane, literal — never the
//! Rust variant that carried it; an absent attribute prints nothing; no
//! source line and no node id rides a dump line (`CARRIED_TRAITS.md`
//! T1 — `Ty::Unknown(n)`/`Ty::Closure(n)` print their lattice name,
//! never their payload). One instruction per line, one block per
//! section.
//!
//! The match over `Instruction` is exhaustive with no `_` arm — a new
//! variant fails to compile until the dump decides, the same law the
//! shape dump rides. The renderer and the skeleton projection
//! (`tests/common/mod.rs` `ir_skeleton`) read the same `IrProgram`; a
//! mismatch between them is a renderer bug, so the two carry the same
//! assertions where the projection asserts (the fast-store terminator
//! invariant).
//!
//! The store rows' `elem` clause prints the cell repr's name —
//! `Int` `Float` `Bool` `Ptr` `Byte` `Any` — with the ownership face
//! (`face row` / `face handle`) beside it for `Row`/`Handle`. That is
//! the one spelling both the 7.3 variant set and 7.4's
//! `TableSet { value: TypedReg, attrs }` can derive (the value's
//! register carries the repr; the attrs carry the face), so the goldens
//! born here cannot move when the store family collapses — the
//! outranking rule of `L7_PORT_MAP.md` §5.4. `TableNew` is not part of
//! that family: its `elem` clause prints the lattice name of the `Ty`
//! the instruction carries.

use super::cell::{
    CellGet, CellSet, CellSetFast, CmpRegs, MoveRegs, NumRegs, NumRegsRhs, PackRegs, PhiRegs,
    UnaryNum,
};
use super::instr::{Instruction, Terminator};
use super::program::{EntryKind, IrProgram};
use crate::abi::{AlmElem, elem_size};
use crate::shape::{LayoutVerdict, Ty};
use std::collections::BTreeSet;
use std::fmt::Write as _;

impl IrProgram {
    pub fn render(&self) -> String {
        let mut out = String::new();
        out.push_str("program: entry ");
        match self.entry {
            EntryKind::Lib => out.push_str("lib"),
            EntryKind::Exe { args } => {
                let _ = write!(out, "exe · takes-arg {args}");
            }
        }
        if let Some(boundary) = self.boundary_elem {
            let _ = write!(out, " · boundary {}", boundary_name(boundary));
        }
        out.push('\n');

        // assert-guard's message clause: a real string mint prints the
        // register, the null register is the absent attribute, and
        // anything else is a shape the lowerer does not mint — loud,
        // never guessed. One pre-pass collects the two definer sets.
        let mut mints: BTreeSet<u32> = BTreeSet::new();
        let mut nulls: BTreeSet<u32> = BTreeSet::new();
        for block in &self.blocks {
            for instr in &block.instrs {
                match instr {
                    Instruction::LoadString { target, .. } => {
                        mints.insert(target.id);
                    }
                    Instruction::LoadNull { target } => {
                        nulls.insert(target.id);
                    }
                    _ => {}
                }
            }
        }

        for block in &self.blocks {
            let _ = writeln!(out, "block b{}", block.id);
            let mut next_bind = 0usize;
            let mut terminated = false;
            for (i, instr) in block.instrs.iter().enumerate() {
                if let Instruction::TableSetFast(fast) = instr {
                    // The one terminator exception: a fast store ends
                    // its block, its `cont bN` clause IS the
                    // continuation jump, and no `jump bN` row prints —
                    // the same invariant the skeleton's `emit_block`
                    // asserts, so the dump and the projection cannot
                    // disagree about the block's shape.
                    assert!(
                        i + 1 == block.instrs.len(),
                        "a fast store must end its block (b{})",
                        block.id
                    );
                    match &block.terminator {
                        Some(Terminator::Jump(b)) if *b == fast.cont() => {}
                        other => panic!(
                            "a fast store's block must jump to its own \
                             continuation — block b{} ends in {other:?} but \
                             the store continues to b{}",
                            block.id,
                            fast.cont()
                        ),
                    }
                    write_instr(&mut out, instr, &mints, &nulls);
                    while next_bind < block.dbg_values.len()
                        && block.dbg_values[next_bind].after == i
                    {
                        write_dbg(&mut out, &block.dbg_values[next_bind]);
                        next_bind += 1;
                    }
                    terminated = true;
                    break;
                }
                write_instr(&mut out, instr, &mints, &nulls);
                while next_bind < block.dbg_values.len() && block.dbg_values[next_bind].after == i {
                    write_dbg(&mut out, &block.dbg_values[next_bind]);
                    next_bind += 1;
                }
            }
            if !terminated {
                write_term(&mut out, &block.terminator);
            }
        }
        out
    }
}

/// The boundary clause's names — `AlmElem`'s, as the brief's header
/// row spells them.
fn boundary_name(elem: AlmElem) -> &'static str {
    match elem {
        AlmElem::Integer => "Int",
        AlmElem::Float => "Float",
        AlmElem::Boolean => "Bool",
        AlmElem::String => "String",
        AlmElem::Any => "Any",
    }
}

/// The lattice's names, not Rust's (`Ty::Flt` prints `Float`). The
/// payloads never print: `Unknown(n)` and `Closure(n)` carry walk
/// identities, and no node id rides a dump line (law 8, T1).
fn ty_name(ty: &Ty) -> String {
    match ty {
        Ty::Pending | Ty::Conflict => {
            unreachable!("flow state never rides the artifact path")
        }
        Ty::Int => "Int".to_string(),
        Ty::Flt => "Float".to_string(),
        Ty::Bool => "Bool".to_string(),
        Ty::Str => "Str".to_string(),
        Ty::Tbl(elem) => format!("Tbl {}", ty_name(elem)),
        Ty::Ffi => "Ffi".to_string(),
        Ty::FfiLib => "FfiLib".to_string(),
        Ty::Async => "Async".to_string(),
        Ty::Any => "Any".to_string(),
        Ty::Closure(_) => "Closure".to_string(),
        Ty::Unknown(_) => "Unknown".to_string(),
    }
}

/// The cell repr's name — the store and load rows' `elem` clause. The
/// repr is what the IR carries and what 7.4's unified store derives
/// from the value's register, so the spelling is 7.4-stable.
fn cell_elem_name(repr: &str) -> &str {
    repr
}

/// A string literal's dump form: quotes escaped, the three named
/// controls named, remaining controls hex-escaped, everything else raw.
fn escape_string(val: &str, out: &mut String) {
    for c in val.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                let _ = write!(out, "\\x{:02X}", c as u32);
            }
            c => out.push(c),
        }
    }
}

fn write_instr(
    out: &mut String,
    instr: &Instruction,
    mints: &BTreeSet<u32>,
    nulls: &BTreeSet<u32>,
) {
    match instr {
        Instruction::BindArgs { target } => {
            let _ = writeln!(out, "  %v{} = bind-args", target.id);
        }
        Instruction::LoadInt { target, val } => {
            let _ = writeln!(out, "  %v{} = load-int {}", target.id, val);
        }
        Instruction::LoadFloat { target, val } => {
            let _ = writeln!(out, "  %v{} = load-float {:?}", target.id, val);
        }
        Instruction::LoadBool { target, val } => {
            let _ = writeln!(out, "  %v{} = load-bool {}", target.id, val);
        }
        Instruction::LoadNull { target } => {
            let _ = writeln!(out, "  %v{} = load-null", target.id);
        }
        Instruction::LoadAnyZero { target } => {
            let _ = writeln!(out, "  %v{} = load-any-zero", target.id);
        }
        Instruction::LoadString { target, val } => {
            out.push_str(&format!("  %v{} = load-string \"", target.id));
            escape_string(val, out);
            out.push_str("\"\n");
        }
        Instruction::StrKeyConst { target, val } => {
            let _ = writeln!(out, "  %v{} = str-key-const {}", target.id, val);
        }
        Instruction::StrKey { target, s } => {
            let _ = writeln!(out, "  %v{} = str-key %v{}", target.id, s.id);
        }
        Instruction::StrLen { target, s } => {
            let _ = writeln!(out, "  %v{} = str-len %v{}", target.id, s.id);
        }
        Instruction::StrConcat { target, l, r } => {
            let _ = writeln!(out, "  %v{} = str-concat %v{} %v{}", target.id, l.id, r.id);
        }
        Instruction::StrToNumber { target, s } => {
            let _ = writeln!(out, "  %v{} = str-tonumber %v{}", target.id, s.id);
        }
        Instruction::AnyLen { target, source } => {
            let _ = writeln!(out, "  %v{} = any-len %v{}", target.id, source.id);
        }
        Instruction::TableLen { target, table } => {
            let _ = writeln!(out, "  %v{} = tbl-len %v{}", target.id, table.id);
        }
        Instruction::AnyPack { target, source } => {
            let (reg, elem) = match source {
                PackRegs::Int(r) => (r.id, "Int"),
                PackRegs::Float(r) => (r.id, "Float"),
                PackRegs::Bool(r) => (r.id, "Bool"),
                PackRegs::Str(r) => (r.id, "Str"),
            };
            let _ = writeln!(
                out,
                "  %v{} = any-pack %v{} : elem {}",
                target.id,
                reg,
                cell_elem_name(elem)
            );
        }
        Instruction::Move(m) => {
            let (target, source) = match m {
                MoveRegs::Int { target, source } => (target.id, source.id),
                MoveRegs::Float { target, source } => (target.id, source.id),
                MoveRegs::Bool { target, source } => (target.id, source.id),
                MoveRegs::Str { target, source } => (target.id, source.id),
                MoveRegs::Ptr { target, source } => (target.id, source.id),
                MoveRegs::Byte { target, source } => (target.id, source.id),
                MoveRegs::Any { target, source } => (target.id, source.id),
            };
            let _ = writeln!(out, "  %v{} = move %v{}", target, source);
        }
        Instruction::Add(n) => write_num_regs(out, "add", n),
        Instruction::Sub(n) => write_num_regs(out, "sub", n),
        Instruction::Mul(n) => write_num_regs(out, "mul", n),
        Instruction::Sitofp { target, source } => {
            let _ = writeln!(out, "  %v{} = sitofp %v{}", target.id, source.id);
        }
        Instruction::Div {
            target,
            left,
            right,
        } => {
            let _ = writeln!(out, "  %v{} = div %v{} %v{}", target.id, left.id, right.id);
        }
        Instruction::IntDiv(n) => write_num_regs_rhs(out, "int-div", n),
        Instruction::Mod(n) => write_num_regs_rhs(out, "mod", n),
        Instruction::Neg(u) => {
            let (target, source, face) = match u {
                UnaryNum::Int { target, source } => (target.id, source.id, "Int"),
                UnaryNum::Float { target, source } => (target.id, source.id, "Float"),
            };
            let _ = writeln!(out, "  %v{} = neg %v{} : {}", target, source, face);
        }
        Instruction::Less(c) => write_cmp_regs(out, "less", c),
        Instruction::Leq(c) => write_cmp_regs(out, "leq", c),
        Instruction::Geq(c) => write_cmp_regs(out, "geq", c),
        Instruction::Eq(c) => write_cmp_regs(out, "eq", c),
        Instruction::Not { target, source } => {
            let _ = writeln!(out, "  %v{} = not %v{}", target.id, source.id);
        }
        Instruction::TableNew {
            target,
            elem,
            flags,
        } => {
            let _ = writeln!(
                out,
                "  %v{} = table-new elem {} esize {} flags 0x{:02X}",
                target.id,
                ty_name(elem),
                elem_size(elem),
                flags
            );
        }
        Instruction::TableGet(g) => {
            let (target, table, key, elem) = match g {
                CellGet::Int {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Int"),
                CellGet::Float {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Float"),
                CellGet::Bool {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Bool"),
                CellGet::Ptr {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Ptr"),
                CellGet::Byte {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Byte"),
                CellGet::Any {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Any"),
            };
            let _ = writeln!(
                out,
                "  %v{} = table-get %v{}[%v{}] : elem {}",
                target,
                table,
                key.id(),
                cell_elem_name(elem)
            );
        }
        Instruction::TableSet(s) => {
            let (table, key, value, elem, face) = match s {
                CellSet::Int {
                    table,
                    index,
                    value,
                } => (table.id, index, value.id, "Int", None),
                CellSet::Float {
                    table,
                    index,
                    value,
                } => (table.id, index, value.id, "Float", None),
                CellSet::Bool {
                    table,
                    index,
                    value,
                } => (table.id, index, value.id, "Bool", None),
                CellSet::Row {
                    table,
                    index,
                    value,
                } => (table.id, index, value.id, "Ptr", Some("row")),
                CellSet::Handle {
                    table,
                    index,
                    value,
                } => (table.id, index, value.id, "Ptr", Some("handle")),
                CellSet::Byte {
                    table,
                    index,
                    value,
                } => (table.id, index, value.id, "Byte", None),
                CellSet::Any {
                    table,
                    index,
                    value,
                } => (table.id, index, value.id, "Any", None),
            };
            match face {
                Some(face) => {
                    let _ = writeln!(
                        out,
                        "  table-set %v{}[%v{}] = %v{} : elem {} face {}",
                        table,
                        key.id(),
                        value,
                        cell_elem_name(elem),
                        face
                    );
                }
                None => {
                    let _ = writeln!(
                        out,
                        "  table-set %v{}[%v{}] = %v{} : elem {}",
                        table,
                        key.id(),
                        value,
                        cell_elem_name(elem)
                    );
                }
            }
        }
        Instruction::TableSetFast(f) => {
            let (table, index, value, elem, face, layout, cont) = match f {
                CellSetFast::Int {
                    table,
                    index,
                    value,
                    layout,
                    cont,
                } => (table.id, index.id, value.id, "Int", None, layout, *cont),
                CellSetFast::Float {
                    table,
                    index,
                    value,
                    layout,
                    cont,
                } => (table.id, index.id, value.id, "Float", None, layout, *cont),
                CellSetFast::Bool {
                    table,
                    index,
                    value,
                    layout,
                    cont,
                } => (table.id, index.id, value.id, "Bool", None, layout, *cont),
                CellSetFast::Row {
                    table,
                    index,
                    value,
                    layout,
                    cont,
                } => (
                    table.id,
                    index.id,
                    value.id,
                    "Ptr",
                    Some("row"),
                    layout,
                    *cont,
                ),
                CellSetFast::Handle {
                    table,
                    index,
                    value,
                    layout,
                    cont,
                } => (
                    table.id,
                    index.id,
                    value.id,
                    "Ptr",
                    Some("handle"),
                    layout,
                    *cont,
                ),
                CellSetFast::Byte {
                    table,
                    index,
                    value,
                    layout,
                    cont,
                } => (table.id, index.id, value.id, "Byte", None, layout, *cont),
                CellSetFast::Any {
                    table,
                    index,
                    value,
                    layout,
                    cont,
                } => (table.id, index.id, value.id, "Any", None, layout, *cont),
            };
            let layout = match layout {
                LayoutVerdict::Dense => "dense",
                LayoutVerdict::Sparse => "sparse",
                // No corpus witness — the skeleton's posture: loud,
                // never a guessed row (the brief's §10).
                LayoutVerdict::Growing | LayoutVerdict::BoundsFail => panic!(
                    "a fast store on a {layout:?} layout has no corpus \
                     witness — the growing split's labels are unpinned"
                ),
            };
            match face {
                Some(face) => {
                    let _ = writeln!(
                        out,
                        "  table-set-fast %v{}[%v{}] = %v{} : elem {} face {} layout {} cont b{}",
                        table,
                        index,
                        value,
                        cell_elem_name(elem),
                        face,
                        layout,
                        cont
                    );
                }
                None => {
                    let _ = writeln!(
                        out,
                        "  table-set-fast %v{}[%v{}] = %v{} : elem {} layout {} cont b{}",
                        table,
                        index,
                        value,
                        cell_elem_name(elem),
                        layout,
                        cont
                    );
                }
            }
        }
        Instruction::TableReserve { table, bound } => {
            let _ = writeln!(out, "  table-reserve %v{}, %v{}", table.id, bound.id);
        }
        Instruction::TableReserveWidened {
            table,
            bound,
            offset,
        } => {
            let _ = writeln!(
                out,
                "  table-reserve-widened %v{}, %v{}, %v{}",
                table.id, bound.id, offset.id
            );
        }
        Instruction::TableFree { table } => {
            let _ = writeln!(out, "  table-free %v{}", table.id);
        }
        Instruction::TableFreeExcept { table, keeps } => {
            assert!(
                !keeps.is_empty(),
                "a TableFreeExcept with no keeps — a plain TableFree is \
                 the instruction for that"
            );
            out.push_str(&format!("  table-free %v{} keep", table.id));
            for keep in keeps {
                let _ = write!(out, " %v{},", keep.id);
            }
            // The list is comma-separated; the last comma is the
            // separator law's trailing artefact — rewrite the tail.
            out.pop();
            out.push('\n');
        }
        Instruction::SysAllocCount { target } => {
            let _ = writeln!(out, "  %v{} = sys-alloc-count", target.id);
        }
        Instruction::SysExecCount { target } => {
            let _ = writeln!(out, "  %v{} = sys-exec-count", target.id);
        }
        Instruction::AsyncCreate { target, lib } => {
            let _ = writeln!(out, "  %v{} = coro-create %v{}", target.id, lib.id);
        }
        Instruction::AsyncResume {
            target,
            handle,
            args,
        } => {
            let _ = writeln!(
                out,
                "  %v{} = coro-resume %v{} %v{}",
                target.id, handle.id, args.id
            );
        }
        Instruction::AsyncYield { target, value } => {
            let _ = writeln!(out, "  %v{} = coro-yield %v{}", target.id, value.id);
        }
        Instruction::AsyncStatus { target, handle } => {
            let _ = writeln!(out, "  %v{} = coro-status %v{}", target.id, handle.id);
        }
        Instruction::AsyncClose { target, handle } => {
            let _ = writeln!(out, "  %v{} = coro-close %v{}", target.id, handle.id);
        }
        Instruction::FfiLoad { target, path } => {
            let _ = writeln!(out, "  %v{} = ffi-load %v{}", target.id, path.id);
        }
        Instruction::FfiArgKind { target, lib } => {
            let _ = writeln!(out, "  %v{} = ffi-arg-kind %v{}", target.id, lib.id);
        }
        Instruction::FfiCall { lib, sym, arg } => {
            out.push_str(&format!("  ffi-call %v{} \"", lib.id));
            escape_string(sym, out);
            let _ = writeln!(out, "\" %v{}", arg.id);
        }
        Instruction::AssertGuard { cond, msg } => {
            if mints.contains(&msg.id) {
                let _ = writeln!(out, "  assert-guard %v{}, %v{}", cond.id, msg.id);
            } else if nulls.contains(&msg.id) {
                let _ = writeln!(out, "  assert-guard %v{}", cond.id);
            } else {
                panic!(
                    "assert-guard's message register %v{} is neither a \
                     string mint nor the null register — a shape the \
                     lowerer does not mint, failing loudly, never guessed",
                    msg.id
                );
            }
        }
        Instruction::ErrorRaise { msg } => {
            let _ = writeln!(out, "  error-raise %v{}", msg.id);
        }
        Instruction::Phi(p) => {
            // The repr names the phi; the incoming pairs ride in
            // order, `(block, register)`.
            let mut line = String::new();
            match p {
                PhiRegs::Int { target, args } => phi_line(&mut line, target.id, "int", args),
                PhiRegs::Float { target, args } => phi_line(&mut line, target.id, "float", args),
                PhiRegs::Bool { target, args } => phi_line(&mut line, target.id, "bool", args),
                PhiRegs::Ptr { target, args } => phi_line(&mut line, target.id, "ptr", args),
                PhiRegs::Any { target, args } => phi_line(&mut line, target.id, "any", args),
            }
            out.push_str(&line);
        }
        Instruction::Print { operands } => {
            assert!(
                !operands.is_empty(),
                "a print with no operands — the checker refuses it"
            );
            out.push_str("  print ");
            for (i, (reg, ty)) in operands.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "%v{}:{}", reg, ty_name(ty));
            }
            out.push('\n');
        }
    }
}

/// One phi row: `%vT = phi <repr> [bA: %vA, bB: %vB…]` — incoming in
/// order, the target's repr names the phi.
fn phi_line<R: super::reg::Repr>(
    out: &mut String,
    target: u32,
    repr: &str,
    args: &[(super::reg::BlockId, super::reg::Reg<R>)],
) {
    assert!(!args.is_empty(), "phi %v{target} with no incoming pairs");
    let _ = write!(out, "  %v{target} = phi {repr} [");
    for (i, (block, reg)) in args.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "b{}: %v{}", block, reg.id);
    }
    out.push_str("]\n");
}

fn write_num_regs(out: &mut String, family: &str, n: &NumRegs) {
    let (target, l, r, face) = match n {
        NumRegs::Int {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Int"),
        NumRegs::Float {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Float"),
    };
    let _ = writeln!(
        out,
        "  %v{} = {} %v{} %v{} : {}",
        target, family, l, r, face
    );
}

fn write_num_regs_rhs(out: &mut String, family: &str, n: &NumRegsRhs) {
    let (target, l, r, face, rhs_const) = match n {
        NumRegsRhs::Int {
            target,
            left,
            right,
            rhs_const,
        } => (target.id, left.id, right.id, "Int", *rhs_const),
        NumRegsRhs::Float {
            target,
            left,
            right,
            rhs_const,
        } => (target.id, left.id, right.id, "Float", *rhs_const),
    };
    // The literal prints only when the divisor is a known constant;
    // `Some(0)` prints `#0` — the runtime trap it forces is behavior,
    // not a dump fact, so the clause stays.
    match rhs_const {
        Some(k) => {
            let _ = writeln!(
                out,
                "  %v{} = {} %v{} %v{} : {} #{}",
                target, family, l, r, face, k
            );
        }
        None => {
            let _ = writeln!(
                out,
                "  %v{} = {} %v{} %v{} : {}",
                target, family, l, r, face
            );
        }
    }
}

fn write_cmp_regs(out: &mut String, family: &str, c: &CmpRegs) {
    let (target, l, r, face) = match c {
        CmpRegs::Int {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Int"),
        CmpRegs::Float {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Float"),
        CmpRegs::Bool {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Bool"),
        CmpRegs::Str {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Str"),
        CmpRegs::Ptr {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Ptr"),
        CmpRegs::Any {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Any"),
    };
    let _ = writeln!(
        out,
        "  %v{} = {} %v{} %v{} : {}",
        target, family, l, r, face
    );
}

fn write_term(out: &mut String, term: &Option<Terminator>) {
    match term {
        Some(Terminator::Jump(b)) => {
            let _ = writeln!(out, "  jump b{b}");
        }
        Some(Terminator::Branch {
            cond,
            true_block,
            false_block,
        }) => {
            let _ = writeln!(
                out,
                "  br %v{} ? b{} : b{}",
                cond.id, true_block, false_block
            );
        }
        Some(Terminator::Return(v)) => {
            let _ = writeln!(out, "  ret %v{}", v.id);
        }
        Some(Terminator::Halt) | None => {
            out.push_str("  ret null\n");
        }
    }
}

fn write_dbg(out: &mut String, bind: &super::instr::DbgBind) {
    match bind.param {
        Some(param) => {
            let _ = writeln!(
                out,
                "  dbg {} %v{} pos {} param {}",
                bind.name, bind.reg, bind.after, param
            );
        }
        None => {
            let _ = writeln!(out, "  dbg {} %v{} pos {}", bind.name, bind.reg, bind.after);
        }
    }
}
