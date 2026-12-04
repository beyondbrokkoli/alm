//! The alm side of the skeleton: the same canonical grammar over
//! `IrProgram` instead of `.ll` text. The backend is the source of
//! every shape here — the projection prints what the backend prints,
//! with the reader's canonicalizations applied — and the reader is the
//! judge: `ir_skeleton(program)` must equal `lock_skeleton(name)`.
//! Scratch slots do not exist in `IrProgram`: six of the seven
//! transparent spellings are single-instruction field reads; only the
//! one-hop literal fold spans instructions, as one body-wide map.

use super::skeleton::{SKELETON_SYMBOLS, Skeleton};
use alm::abi::{ALM_ARG_NONE, AlmElem, elem_kind_code, elem_size};
use alm::ir::{
    AnyReg, BasicBlock, BlockId, CellGet, CmpRegs, Instr, Instruction, IrProgram, MoveRegs,
    NumRegs, NumRegsRhs, PackRegs, PhiRegs, RegId, StoreAttrs, StoreFace, TableKey, Terminator,
    TypedReg, UnaryNum,
};
use alm::shape::{LayoutVerdict, Ty};
use std::collections::{BTreeMap, BTreeSet};

/// The pre-pass: every fact a kept line can need, collected in one
/// scan. SSA uniqueness and block validity fail here, with the case's
/// name — the reader's own checks, mirrored.
struct IrFacts {
    valid_blocks: BTreeSet<BlockId>,
    defined_regs: BTreeSet<RegId>,
    literals: BTreeMap<RegId, String>,
    str_pool: BTreeSet<String>,
}

/// The register an instruction defines, if any — exhaustive over all
/// 52 variants. `collect_facts` uses it for the SSA check.
fn def_reg(instr: &Instruction) -> Option<RegId> {
    match instr.view() {
        Instr::LoadInt { target, .. } => Some(target.id),
        Instr::StrKey { target, .. } => Some(target.id),
        Instr::StrKeyConst { target, .. } => Some(target.id),
        Instr::LoadFloat { target, .. } => Some(target.id),
        Instr::LoadBool { target, .. } => Some(target.id),
        Instr::LoadAnyZero { target } => Some(target.id),
        Instr::LoadString { target, .. } => Some(target.id),
        Instr::StrLen { target, .. } => Some(target.id),
        Instr::StrConcat { target, .. } => Some(target.id),
        Instr::StrToNumber { target, .. } => Some(target.id),
        Instr::AnyLen { target, .. } => Some(target.id),
        Instr::TableLen { target, .. } => Some(target.id),
        Instr::AnyPack { target, .. } => Some(target.id),
        Instr::LoadNull { target } => Some(target.id),
        Instr::BindArgs { target } => Some(target.id),
        Instr::TableNew { target, .. } => Some(target.id),
        Instr::SysAllocCount { target } => Some(target.id),
        Instr::SysExecCount { target } => Some(target.id),
        Instr::AsyncCreate { target, .. } => Some(target.id),
        Instr::AsyncResume { target, .. } => Some(target.id),
        Instr::AsyncYield { target, .. } => Some(target.id),
        Instr::AsyncStatus { target, .. } => Some(target.id),
        Instr::AsyncClose { target, .. } => Some(target.id),
        Instr::FfiLoad { target, .. } => Some(target.id),
        Instr::FfiArgKind { target, .. } => Some(target.id),
        Instr::Sitofp { target, .. } => Some(target.id),
        Instr::Div { target, .. } => Some(target.id),
        Instr::Not { target, .. } => Some(target.id),
        Instr::Move(m) => Some(match m {
            MoveRegs::Int { target, .. } => target.id,
            MoveRegs::Float { target, .. } => target.id,
            MoveRegs::Bool { target, .. } => target.id,
            MoveRegs::Str { target, .. } => target.id,
            MoveRegs::Ptr { target, .. } => target.id,
            MoveRegs::Byte { target, .. } => target.id,
            MoveRegs::Any { target, .. } => target.id,
        }),
        Instr::TableGet(g) => Some(match g {
            CellGet::Int { target, .. } => target.id,
            CellGet::Float { target, .. } => target.id,
            CellGet::Bool { target, .. } => target.id,
            CellGet::Ptr { target, .. } => target.id,
            CellGet::Byte { target, .. } => target.id,
            CellGet::Any { target, .. } => target.id,
        }),
        Instr::Add(n) | Instr::Sub(n) | Instr::Mul(n) => Some(match n {
            NumRegs::Int { target, .. } => target.id,
            NumRegs::Float { target, .. } => target.id,
        }),
        Instr::IntDiv(n) | Instr::Mod(n) => Some(match n {
            NumRegsRhs::Int { target, .. } => target.id,
            NumRegsRhs::Float { target, .. } => target.id,
        }),
        Instr::Neg(u) => Some(match u {
            UnaryNum::Int { target, .. } => target.id,
            UnaryNum::Float { target, .. } => target.id,
        }),
        Instr::Less(c) | Instr::Leq(c) | Instr::Geq(c) | Instr::Eq(c) => Some(match c {
            CmpRegs::Int { target, .. } => target.id,
            CmpRegs::Float { target, .. } => target.id,
            CmpRegs::Bool { target, .. } => target.id,
            CmpRegs::Str { target, .. } => target.id,
            CmpRegs::Ptr { target, .. } => target.id,
            CmpRegs::Any { target, .. } => target.id,
        }),
        Instr::Phi(p) => Some(match p {
            PhiRegs::Int { target, .. } => target.id,
            PhiRegs::Float { target, .. } => target.id,
            PhiRegs::Bool { target, .. } => target.id,
            PhiRegs::Ptr { target, .. } => target.id,
            PhiRegs::Any { target, .. } => target.id,
        }),
        Instr::AssertGuard { .. }
        | Instr::ErrorRaise { .. }
        | Instr::TableReserve { .. }
        | Instr::TableReserveWidened { .. }
        | Instr::TableSetFast { .. }
        | Instr::TableSet { .. }
        | Instr::TableFree { .. }
        | Instr::TableFreeExcept { .. }
        | Instr::FfiCall { .. }
        | Instr::Print { .. } => None,
        // [len-run] The ctor's positional stamp mints no cell seams.
        &Instr::TableBorderSet { .. } => None,
    }
}

fn collect_facts(program: &IrProgram, where_: &str) -> IrFacts {
    assert!(
        !program.blocks.is_empty(),
        "{where_}: a program with no blocks has no @alm_exec body"
    );
    let mut facts = IrFacts {
        valid_blocks: BTreeSet::new(),
        defined_regs: BTreeSet::new(),
        literals: BTreeMap::new(),
        str_pool: BTreeSet::new(),
    };
    for block in &program.blocks {
        if !facts.valid_blocks.insert(block.id) {
            panic!("{where_}: redefined block id b{}", block.id);
        }
        for (i, instr) in block.instrs.iter().enumerate() {
            if let Some(reg) = def_reg(instr)
                && !facts.defined_regs.insert(reg)
            {
                panic!(
                    "{where_}: redefined %v{reg} (block b{}, instruction {i})",
                    block.id
                );
            }
            match instr.view() {
                // The five literal-load shapes the reader folds, one
                // hop only: `add i64 0, C` (LoadInt and StrKeyConst
                // alike), `fadd double 0.0, X`, `or i1 0, B`,
                // `inttoptr i64 0 to ptr` (null), `add i128 0, 0`.
                Instr::LoadInt { target, val } => {
                    facts.literals.insert(target.id, val.to_string());
                }
                Instr::StrKeyConst { target, val } => {
                    facts.literals.insert(target.id, val.to_string());
                }
                Instr::LoadFloat { target, val } => {
                    // X is the backend's own spelling (`spell_double`):
                    // the literal the reader folds out of the .ll is the
                    // token the backend wrote, so the mirror writes the
                    // same token rather than a second formatter.
                    facts
                        .literals
                        .insert(target.id, alm::backend::spell_double(*val));
                }
                Instr::LoadBool { target, val } => {
                    facts
                        .literals
                        .insert(target.id, (if *val { "1" } else { "0" }).to_string());
                }
                Instr::LoadAnyZero { target } => {
                    facts.literals.insert(target.id, "0".to_string());
                }
                Instr::LoadNull { target } => {
                    facts.literals.insert(target.id, "null".to_string());
                }
                // A string's pooled handle is a register, never a
                // literal — its bytes enter the strtab pool.
                Instr::LoadString { val, .. } => {
                    facts.str_pool.insert(val.clone());
                }
                // NOTE for the day FfiCall support lands: the backend
                // pools `FfiCall.sym` in the same strtab (its dedup
                // differs — it pushes every sym). Moot while FfiCall
                // fails loudly below.
                _ => {}
            }
        }
    }
    facts
}

/// The canonical line builders. `lines` and the counters can only
/// move together: each builder pushes its one line and bumps its one
/// count.
struct Emitter<'a> {
    facts: &'a IrFacts,
    sk: Skeleton,
    where_: String,
}

/// A store's two symbol facts, the same derivation on either lane:
/// a row is a `Ptr` value the destination OWNS — the attrs say so,
/// never the register (a string is a `Ptr` value too, and a handle) —
/// and the Any face is an `Any` register. The rest is the plain store.
fn store_faces(value: &TypedReg, attrs: &StoreAttrs) -> (bool, bool) {
    (
        attrs.face == Some(StoreFace::Row),
        matches!(value.reg, AnyReg::Any(_)),
    )
}

impl Emitter<'_> {
    /// One operand: the one-hop literal fold, or the raw `%vN`.
    fn op(&self, reg: RegId) -> String {
        assert!(
            self.facts.defined_regs.contains(&reg),
            "{}: operand %v{reg} has no definition in the program",
            self.where_
        );
        self.facts
            .literals
            .get(&reg)
            .cloned()
            .unwrap_or_else(|| format!("%v{reg}"))
    }

    fn key(&self, key: &TableKey) -> String {
        self.op(key.id())
    }

    fn call(&mut self, sym: &str, result: Option<String>, operands: Vec<String>) {
        assert!(
            SKELETON_SYMBOLS.contains(&sym),
            "{}: unknown skeleton symbol @{sym}",
            self.where_
        );
        let mut parts = Vec::new();
        if let Some(result) = result {
            parts.push(result);
        }
        parts.extend(operands);
        self.sk.lines.push(if parts.is_empty() {
            format!("call @{sym}")
        } else {
            format!("call @{sym} {}", parts.join(" "))
        });
        self.sk.calls += 1;
        *self.sk.symbols.entry(sym.to_string()).or_default() += 1;
    }

    fn br(&mut self, cond: Option<String>, target: BlockId, false_block: Option<BlockId>) {
        assert!(
            self.facts.valid_blocks.contains(&target),
            "{}: branch to unknown block b{target}",
            self.where_
        );
        let mut parts = Vec::new();
        if let Some(cond) = cond {
            parts.push(cond);
        }
        parts.push(format!("%b{target}"));
        if let Some(false_block) = false_block {
            assert!(
                self.facts.valid_blocks.contains(&false_block),
                "{}: branch to unknown block b{false_block}",
                self.where_
            );
            parts.push(format!("%b{false_block}"));
        }
        self.sk.lines.push(format!("br {}", parts.join(" ")));
        self.sk.brs += 1;
    }

    fn ret(&mut self, value: String) {
        self.sk.lines.push(format!("ret {value}"));
        self.sk.rets += 1;
    }

    fn phi(&mut self, target: RegId, args: impl ExactSizeIterator<Item = (BlockId, RegId)>) {
        let args: Vec<(BlockId, RegId)> = args.collect();
        assert!(
            !args.is_empty(),
            "{}: phi %v{target} with no incoming pairs",
            self.where_
        );
        let mut parts = vec![format!("%v{target}")];
        for (block, reg) in &args {
            assert!(
                self.facts.valid_blocks.contains(block),
                "{}: phi %v{target} takes an unknown block b{block}",
                self.where_
            );
            parts.push(self.op(*reg));
            parts.push(format!("%b{block}"));
        }
        self.sk.lines.push(format!("phi {}", parts.join(" ")));
        self.sk.phis += 1;
    }

    fn emit_block(&mut self, block: &BasicBlock) {
        for (i, instr) in block.instrs.iter().enumerate() {
            if let Instr::TableSetFast { cont, .. } = instr.view() {
                let cont = *cont;
                // The backend asserts the invariant itself: a fast
                // store ends its block, the block jumps to its own
                // continuation, and the store's `br` prints inside the
                // store — the terminator is not printed twice.
                assert!(
                    i + 1 == block.instrs.len(),
                    "{}: a fast store must end its block (b{})",
                    self.where_,
                    block.id
                );
                match &block.terminator {
                    Some(Terminator::Jump(b)) if *b == cont => {}
                    other => panic!(
                        "{}: a fast store's block must jump to its own \
                         continuation — block b{} ends in {other:?} but the \
                         store continues to b{}",
                        self.where_, block.id, cont
                    ),
                }
                self.emit_fast_store(instr);
                self.br(None, cont, None);
                return;
            }
            self.emit_instr(instr);
        }
        self.emit_term(&block.terminator);
    }

    /// The fast store's line. `emit_block` routes it here as its
    /// block's last instruction; the symbols derive from the face and
    /// the value's repr — the same two facts the checked store reads
    /// (`store_faces`), on the admitted key.
    fn emit_fast_store(&mut self, instr: &Instruction) {
        let Instr::TableSetFast {
            table,
            key,
            value,
            attrs,
            layout,
            ..
        } = instr.view()
        else {
            unreachable!("emit_block routes only a fast store to emit_fast_store")
        };
        let (row_symbol, any_face) = store_faces(value, attrs);
        let (table, key, value) = (table.id, key.id, value.reg.id());
        match layout {
            LayoutVerdict::Dense => {
                // Dense prints no call: a raw GEP store the reader drops.
            }
            LayoutVerdict::Sparse => {
                // The checked call names the face — `checked_store`.
                let sym = if any_face {
                    "alm_tbl_set_any"
                } else if row_symbol {
                    "alm_tbl_set_row"
                } else {
                    "alm_tbl_set"
                };
                self.call(
                    sym,
                    None,
                    vec![self.op(table), self.op(key), self.op(value)],
                );
            }
            LayoutVerdict::Growing | LayoutVerdict::BoundsFail => panic!(
                "{}: a fast store on a {layout:?} layout has no corpus \
                 witness — the growing split's labels are unpinned",
                self.where_
            ),
        }
    }

    fn emit_term(&mut self, term: &Option<Terminator>) {
        match term {
            Some(Terminator::Jump(b)) => self.br(None, *b, None),
            Some(Terminator::Branch {
                cond,
                true_block,
                false_block,
            }) => self.br(Some(self.op(cond.id)), *true_block, Some(*false_block)),
            Some(Terminator::Return(v)) => self.ret(self.op(v.id)),
            Some(Terminator::Halt) | None => self.ret("null".to_string()),
        }
    }

    fn emit_instr(&mut self, instr: &Instruction) {
        match instr.view() {
            // Literal loads, moves and the scalar arithmetic print no
            // kept line (the reader drops them; `%vN.bz` is the one
            // mangled temp that survives, below).
            Instr::LoadInt { .. }
            | Instr::StrKeyConst { .. }
            | Instr::LoadFloat { .. }
            | Instr::LoadBool { .. }
            | Instr::LoadAnyZero { .. }
            | Instr::LoadString { .. }
            | Instr::LoadNull { .. }
            | Instr::BindArgs { .. }
            | Instr::Move(_)
            | Instr::Add(_)
            | Instr::Sub(_)
            | Instr::Mul(_)
            | Instr::Sitofp { .. }
            | Instr::Div { .. }
            | Instr::Neg(_)
            | Instr::Not { .. } => {}
            Instr::StrKey { target, s } => self.call(
                "alm_str_key",
                Some(format!("%v{}", target.id)),
                vec![self.op(s.id)],
            ),
            Instr::StrLen { target, s } => self.call(
                "alm_str_len",
                Some(format!("%v{}", target.id)),
                vec![self.op(s.id)],
            ),
            Instr::StrConcat { target, l, r } => self.call(
                "alm_str_concat",
                Some(format!("%v{}", target.id)),
                vec![self.op(l.id), self.op(r.id)],
            ),
            Instr::StrToNumber { target, s } => self.call(
                "alm_str_tonumber",
                Some(format!("%v{}", target.id)),
                vec![self.op(s.id)],
            ),
            Instr::AssertGuard { cond, msg } => self.call(
                "alm_assert_guard",
                None,
                vec![self.op(cond.id), self.op(msg.id)],
            ),
            Instr::ErrorRaise { msg } => self.call("alm_error_raise", None, vec![self.op(msg.id)]),
            Instr::AnyLen { target, source } => self.call(
                "alm_any_len",
                Some(format!("%v{}", target.id)),
                vec![self.op(source.id)],
            ),
            Instr::TableLen { target, table } => self.call(
                "alm_tbl_len",
                Some(format!("%v{}", target.id)),
                vec![self.op(table.id)],
            ),
            Instr::AnyPack { target, source } => match source {
                PackRegs::Int(r) => self.call(
                    "alm_any_from_int",
                    Some(format!("%v{}", target.id)),
                    vec![self.op(r.id)],
                ),
                PackRegs::Float(r) => self.call(
                    "alm_any_from_float",
                    Some(format!("%v{}", target.id)),
                    vec![self.op(r.id)],
                ),
                // The backend zexts the Bool into a temp named after
                // the TARGET (`%v{t}.bz`) and calls with that spelling;
                // the reader keeps it verbatim.
                PackRegs::Bool(_) => self.call(
                    "alm_any_from_bool",
                    Some(format!("%v{}", target.id)),
                    vec![format!("%v{}.bz", target.id)],
                ),
                PackRegs::Str(r) => self.call(
                    "alm_any_from_str",
                    Some(format!("%v{}", target.id)),
                    vec![self.op(r.id)],
                ),
            },
            Instr::TableNew {
                target,
                elem,
                flags,
            } => {
                let byte = flags | (elem_kind_code(elem) << 1);
                self.call(
                    "alm_tbl_new",
                    Some(format!("%v{}", target.id)),
                    vec![elem_size(elem).to_string(), byte.to_string()],
                );
            }
            Instr::TableGet(g) => {
                let (target, table, index, any_face) = match g {
                    CellGet::Int {
                        target,
                        table,
                        index,
                    } => (target.id, table.id, index, false),
                    CellGet::Float {
                        target,
                        table,
                        index,
                    } => (target.id, table.id, index, false),
                    CellGet::Bool {
                        target,
                        table,
                        index,
                    } => (target.id, table.id, index, false),
                    CellGet::Ptr {
                        target,
                        table,
                        index,
                    } => (target.id, table.id, index, false),
                    CellGet::Byte {
                        target,
                        table,
                        index,
                    } => (target.id, table.id, index, false),
                    CellGet::Any {
                        target,
                        table,
                        index,
                    } => (target.id, table.id, index, true),
                };
                let (sym, esize) = if any_face {
                    (
                        match index {
                            TableKey::Int(_) => "alm_tbl_get_any",
                            TableKey::Str(_) => "alm_tbl_get_any_skey",
                        },
                        None,
                    )
                } else {
                    (
                        match index {
                            TableKey::Int(_) => "alm_tbl_get",
                            TableKey::Str(_) => "alm_tbl_get_skey",
                        },
                        // The cell repr's width, not `elem_size`: the
                        // Byte face is one byte even where the elem
                        // face's `elem_size` says eight (the backend
                        // prints `E::esize()`).
                        Some(match g {
                            CellGet::Bool { .. } | CellGet::Byte { .. } => 1u64,
                            _ => 8,
                        }),
                    )
                };
                let mut operands = vec![self.op(table), self.key(index)];
                if let Some(esize) = esize {
                    operands.push(esize.to_string());
                }
                self.call(sym, Some(format!("%v{target}")), operands);
            }
            Instr::TableSet {
                table,
                key,
                value,
                attrs,
            } => {
                let (is_row, any_face) = store_faces(value, attrs);
                let (table, index, value) = (table.id, *key, value.reg.id());
                // Both integer and string keys split Handle vs Row at the
                // ABI boundary (mirroring `emit_table_set`).
                let sym = if any_face {
                    match index {
                        TableKey::Int(_) => "alm_tbl_set_any",
                        TableKey::Str(_) => "alm_tbl_set_any_skey",
                    }
                } else {
                    match (is_row, index) {
                        (true, TableKey::Str(_)) => "alm_tbl_set_row_skey",
                        (false, TableKey::Str(_)) => "alm_tbl_set_skey",
                        (true, TableKey::Int(_)) => "alm_tbl_set_row",
                        (false, TableKey::Int(_)) => "alm_tbl_set",
                    }
                };
                self.call(
                    sym,
                    None,
                    vec![self.op(table), self.key(&index), self.op(value)],
                );
            }
            Instr::TableSetFast { .. } => {
                panic!(
                    "{}: a fast store reached the plain instruction walk — \
                     it only emits as its block's last instruction",
                    self.where_
                );
            }
            Instr::TableFree { table } => {
                self.call("alm_tbl_free", None, vec![self.op(table.id)]);
            }
            Instr::TableFreeExcept { table, keeps } => {
                // One keep names `alm_tbl_free_except`; two or more
                // name `…_n` with the count last — the keeps ride the
                // `%kfN` alloca in order.
                assert!(
                    !keeps.is_empty(),
                    "{}: a TableFreeExcept with no keeps — a plain \
                     TableFree is the instruction for that",
                    self.where_
                );
                if keeps.len() == 1 {
                    self.call(
                        "alm_tbl_free_except",
                        None,
                        vec![self.op(table.id), self.op(keeps[0].id)],
                    );
                } else {
                    let mut operands: Vec<String> = vec![self.op(table.id)];
                    operands.extend(keeps.iter().map(|k| self.op(k.id)));
                    operands.push(keeps.len().to_string());
                    self.call("alm_tbl_free_except_n", None, operands);
                }
            }
            Instr::TableBorderSet { target, count } => self.call(
                "alm_tbl_border_set",
                None,
                vec![self.op(target.id), format!("{count}")],
            ),
            Instr::TableReserve { table, bound } => self.call(
                "alm_tbl_reserve",
                None,
                vec![self.op(table.id), self.op(bound.id)],
            ),
            Instr::TableReserveWidened {
                table,
                bound,
                offset,
            } => self.call(
                "alm_tbl_reserve_widened",
                None,
                vec![self.op(table.id), self.op(bound.id), self.op(offset.id)],
            ),
            Instr::SysAllocCount { target } => {
                self.call("sys_alloc_count", Some(format!("%v{}", target.id)), vec![]);
            }
            Instr::SysExecCount { target } => {
                self.call("sys_exec_count", Some(format!("%v{}", target.id)), vec![]);
            }
            Instr::AsyncCreate { target, lib } => self.call(
                "alm_coro_create",
                Some(format!("%v{}", target.id)),
                vec![self.op(lib.id)],
            ),
            Instr::AsyncResume {
                target,
                handle,
                args,
            } => self.call(
                "alm_coro_resume",
                Some(format!("%v{}", target.id)),
                vec![self.op(handle.id), self.op(args.id)],
            ),
            Instr::AsyncYield { target, value } => self.call(
                "alm_coro_yield",
                Some(format!("%v{}", target.id)),
                vec![self.op(value.id)],
            ),
            Instr::AsyncStatus { target, handle } => self.call(
                "alm_coro_status",
                Some(format!("%v{}", target.id)),
                vec![self.op(handle.id)],
            ),
            Instr::AsyncClose { target, handle } => self.call(
                "alm_coro_close",
                Some(format!("%v{}", target.id)),
                vec![self.op(handle.id)],
            ),
            Instr::FfiLoad { target, path } => self.call(
                "alm_ffi_load",
                Some(format!("%v{}", target.id)),
                vec![self.op(path.id)],
            ),
            Instr::FfiArgKind { target, lib } => self.call(
                "alm_ffi_arg_kind",
                Some(format!("%v{}", target.id)),
                vec![self.op(lib.id)],
            ),
            // The backend prints the ffi symbol through the strtab's
            // global — a spelling the reader never resolved, with no
            // lock witness. Fail loudly; never guess.
            Instr::FfiCall { .. } => panic!(
                "{}: FfiCall has no lock witness and its .ll spelling is \
                 unpinned — failing loudly, never guessing",
                self.where_
            ),
            // The div-zero guard: a zero divisor is a runtime trap, so
            // a statically non-zero constant divisor skips the guard —
            // `Some(k) if k != 0` vs everything else, exactly the
            // backend's match, `mod_op` alike. One argument: the divisor.
            Instr::IntDiv(n) | Instr::Mod(n) => match n {
                NumRegsRhs::Int {
                    right, rhs_const, ..
                } if !matches!(rhs_const, Some(k) if *k != 0) => {
                    self.call("alm_div_zero_guard", None, vec![self.op(right.id)]);
                }
                _ => {}
            },
            // The backend's `cmp_regs` sends every Any-face comparison
            // to `alm_any_eq` — the result is `%a{target}.eq`,
            // canonicalized to `%v{target}`.
            Instr::Less(c) | Instr::Leq(c) | Instr::Geq(c) | Instr::Eq(c) => {
                if let CmpRegs::Any {
                    target,
                    left,
                    right,
                } = c
                {
                    self.call(
                        "alm_any_eq",
                        Some(format!("%v{}", target.id)),
                        vec![self.op(left.id), self.op(right.id)],
                    );
                }
            }
            Instr::Phi(p) => match p {
                PhiRegs::Int { target, args } => {
                    self.phi(target.id, args.iter().map(|&(b, r)| (b, r.id)))
                }
                PhiRegs::Float { target, args } => {
                    self.phi(target.id, args.iter().map(|&(b, r)| (b, r.id)))
                }
                PhiRegs::Bool { target, args } => {
                    self.phi(target.id, args.iter().map(|&(b, r)| (b, r.id)))
                }
                PhiRegs::Ptr { target, args } => {
                    self.phi(target.id, args.iter().map(|&(b, r)| (b, r.id)))
                }
                PhiRegs::Any { target, args } => {
                    self.phi(target.id, args.iter().map(|&(b, r)| (b, r.id)))
                }
            },
            Instr::Print { operands } => {
                for (i, (reg, ty)) in operands.iter().enumerate() {
                    if i > 0 {
                        self.call("alm_print_sep", None, vec![]);
                    }
                    match ty {
                        Ty::Int => self.call("alm_print_int", None, vec![self.op(*reg)]),
                        Ty::Flt => self.call("alm_print_float", None, vec![self.op(*reg)]),
                        Ty::Bool => self.call("alm_print_bool", None, vec![self.op(*reg)]),
                        Ty::Str => self.call("alm_print_string", None, vec![self.op(*reg)]),
                        Ty::Any => self.call("alm_any_print", None, vec![self.op(*reg)]),
                        // The undecided operand prints as a literal 0 —
                        // the register is ignored.
                        Ty::Unknown(_) => {
                            self.call("alm_print_int", None, vec!["0".to_string()]);
                        }
                        Ty::Tbl(_) => panic!("{}: tables cannot be printed", self.where_),
                        Ty::Ffi | Ty::FfiLib | Ty::Async => {
                            panic!("{}: the module surfaces cannot be printed", self.where_)
                        }
                        Ty::Closure(_) => panic!("{}: closures cannot be printed", self.where_),
                        Ty::Pending | Ty::Conflict => {
                            unreachable!("flow state never rides the artifact path")
                        }
                    }
                }
                self.call("alm_print_nl", None, vec![]);
            }
        }
    }
}

/// The alm side of the skeleton: the canonical grammar over
/// `IrProgram`. The two backend-minted datums ride the same way the
/// reader reads them: `arg_kind` is the boundary elem's kind code (−1
/// when absent), and `strreg` is the string pool's size, `None` when
/// empty — the registry is emitted only when non-empty.
pub fn ir_skeleton(program: &IrProgram) -> Skeleton {
    let where_ = program.source_file.display().to_string();
    let facts = collect_facts(program, &where_);
    let sk = Skeleton {
        strreg: (!facts.str_pool.is_empty()).then_some(facts.str_pool.len() as u64),
        arg_kind: Some(program.boundary_elem.map_or(ALM_ARG_NONE, AlmElem::kind)),
        ..Skeleton::default()
    };
    let mut em = Emitter {
        facts: &facts,
        sk,
        where_,
    };
    // The backend's entry prologue: `entry:` ends in one `br label
    // %b0` — the census counts it.
    assert_eq!(
        program.blocks[0].id, 0,
        "{}: the entry block is b0, got b{}",
        em.where_, program.blocks[0].id
    );
    em.br(None, program.blocks[0].id, None);
    for block in &program.blocks {
        em.emit_block(block);
    }
    em.sk
}
