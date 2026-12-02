//! The backend — mirror `backend.rs` @ 87aca4c, lines 311–1116:
//! `generate_llvm_ir`, whole (`L8_DESIGN.md` §3 — the port map). The
//! emitter's other halves are the sibling modules: `debug` (35–212),
//! `seams` (214–309), `table` (1118–1366, 1506–1774), `ops` (1368–1504,
//! 1776–2006). The size law splits the file; no function is taken apart.
//!
//! The deltas are the seam report's, nothing else: readers match
//! `instr.view()`; the runtime codes come from `crate::abi`; the five
//! trace pokes (`M:424, 547, 608, 614, 928`) and `use alm_rt::trace`
//! are never ported, each receipted (`LAYER_NOTES.md` → L8).
//!
//! Section order is law 7 of the design note: globals, registry, head,
//! anchor, code, alias-scope md, debug tail.

mod debug;
mod ops;
mod seams;
mod table;

use crate::abi::{self, ALM_ARG_NONE};
use crate::diag::Diagnostic;
use crate::ir::{DbgBind, EntryKind, Instr, IrProgram, PackRegs, PhiRegs, Terminator};
use crate::shape::Ty;
use debug::{DebugMeta, attach_dbg, flush_binds, llvm_bytes};
use ops::{cmp_regs, emit_phi, floor_div_regs, math_regs, mod_regs, neg_regs};
use seams::{assert_labels_closed, plan_seams};
use std::collections::HashMap;
use table::{TableDecls, emit_cell_get, emit_cell_set, emit_cell_set_fast, emit_move};

pub fn generate_llvm_ir(program: &IrProgram) -> Result<String, Vec<Diagnostic>> {
    let mut globals = String::new();
    let mut dbg = DebugMeta::new(&program.source_file);
    let mut needs_dbg_value_decl = false;
    let mut str_pool: HashMap<&str, (String, u32)> = HashMap::new();
    let mut str_order: Vec<String> = Vec::new();
    let mut str_idx = 0;
    let mut needs_floor_decl = false;
    let mut needs_div_guard = false;
    let mut needs_tbl_new_decl = false;
    let mut needs_tbl_reserve_decl = false;
    let mut needs_tbl_reserve_widened_decl = false;
    let mut needs_tbl_free_decl = false;
    let mut needs_tbl_free_except_decl = false;
    let mut needs_tbl_free_except_n_decl = false;
    let mut tbl_decls = TableDecls::default();
    let mut needs_str_len_decl = false;
    let mut needs_str_concat_decl = false;
    let mut needs_assert_guard_decl = false;
    let mut needs_error_raise_decl = false;
    let mut needs_str_tonumber_decl = false;
    let mut needs_str_key_decl = false;
    let mut needs_sys_alloc_count_decl = false;
    let mut needs_sys_exec_count_decl = false;
    let mut needs_coro_decls = false;
    let mut needs_ffi_load_decl = false;
    let mut needs_ffi_arg_kind_decl = false;
    let mut needs_ffi_call_decl = false;
    let mut needs_any_print_decl = false;
    let mut needs_any_eq_decl = false;
    let mut needs_any_len_decl = false;
    let mut needs_tbl_len_decl = false;
    let mut needs_any_from: u8 = 0;
    let mut needs_hdr_md = false;
    let mut ks = 0usize;
    let seam_plan = plan_seams(program);

    let mut allocas = String::new();
    let mut code = String::new();

    for block in &program.blocks {
        for instr in &block.instrs {
            if let Instr::LoadString { val, .. } = instr.view()
                && !str_pool.contains_key(val.as_str())
            {
                let g = format!("@.str.{}", str_idx);
                str_idx += 1;
                str_order.push(g.clone());
                globals.push_str(&format!(
                    "{} = private unnamed_addr constant [{} x i8] c\"{}\\00\"\n",
                    g,
                    val.len() + 1,
                    llvm_bytes(val.as_bytes())
                ));
                str_pool.insert(val.as_str(), (g, (str_order.len() - 1) as u32));
            }
        }
    }
    for block in &program.blocks {
        for instr in &block.instrs {
            if let Instr::FfiCall { sym, .. } = instr.view()
                && !str_pool.contains_key(sym.as_str())
            {
                let g = format!("@.str.{}", str_idx);
                str_idx += 1;
                str_order.push(g.clone());
                globals.push_str(&format!(
                    "{} = private unnamed_addr constant [{} x i8] c\"{}\\00\"\n",
                    g,
                    sym.len() + 1,
                    llvm_bytes(sym.as_bytes())
                ));
                str_pool.insert(sym.as_str(), (g, u32::MAX));
            }
        }
    }

    for block in &program.blocks {
        code.push_str(&format!("\nb{}:\n", block.id));

        let mut pending_binds: Vec<&DbgBind> = Vec::new();

        for (ii, instr) in block.instrs.iter().enumerate() {
            if !matches!(instr.view(), Instr::Phi(_)) {
                flush_binds(
                    &mut code,
                    &mut needs_dbg_value_decl,
                    &mut dbg,
                    &mut pending_binds,
                );
            }
            let start = code.len();
            match instr.view() {
                Instr::LoadInt { target, val } => {
                    code.push_str(&format!("  %v{} = add i64 0, {}\n", target.id, val))
                }
                Instr::StrKeyConst { target, val } => {
                    code.push_str(&format!("  %v{} = add i64 0, {}\n", target.id, val))
                }
                Instr::LoadFloat { target, val } => {
                    code.push_str(&format!("  %v{} = fadd double 0.0, {:?}\n", target.id, val))
                }
                Instr::LoadBool { target, val } => code.push_str(&format!(
                    "  %v{} = or i1 0, {}\n",
                    target.id,
                    if *val { 1 } else { 0 }
                )),
                Instr::LoadAnyZero { target } => {
                    code.push_str(&format!("  %v{} = add i128 0, 0\n", target.id))
                }
                Instr::LoadString { target, val } => {
                    let slot = match str_pool.get(val.as_str()) {
                        Some(entry) => entry.1,
                        None => unreachable!("LoadString content missed by the strtab pre-pass"),
                    };
                    let f = ks;
                    ks += 1;
                    code.push_str(&format!(
                        "  %ts{f}.slot = getelementptr inbounds [{n} x ptr], ptr @.alm_strtab, i64 0, i64 {slot}\n\
                         %v{t} = load ptr, ptr %ts{f}.slot\n",
                        f = f,
                        n = str_order.len(),
                        slot = slot,
                        t = target.id
                    ));
                }
                Instr::StrLen { target, s } => {
                    needs_str_len_decl = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_str_len(ptr %v{})\n",
                        target.id, s.id
                    ));
                }
                Instr::StrConcat { target, l, r } => {
                    needs_str_concat_decl = true;
                    code.push_str(&format!(
                        "  %v{} = call ptr @alm_str_concat(ptr %v{}, ptr %v{})\n",
                        target.id, l.id, r.id
                    ));
                }
                Instr::AssertGuard { cond, msg } => {
                    needs_assert_guard_decl = true;
                    // Bool rides i1 in the IR; the C-visible guard takes
                    // the widened form.
                    let f = ks;
                    ks += 1;
                    code.push_str(&format!(
                        "  %ts{f}.wide = zext i1 %v{c} to i64\n  call void @alm_assert_guard(i64 %ts{f}.wide, ptr %v{m})\n",
                        f = f,
                        c = cond.id,
                        m = msg.id
                    ));
                }
                Instr::ErrorRaise { msg } => {
                    needs_error_raise_decl = true;
                    code.push_str(&format!("  call void @alm_error_raise(ptr %v{})\n", msg.id));
                }
                Instr::StrToNumber { target, s } => {
                    needs_str_tonumber_decl = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_str_tonumber(ptr %v{})\n",
                        target.id, s.id
                    ));
                }
                Instr::StrKey { target, s } => {
                    needs_str_key_decl = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_str_key(ptr %v{})\n",
                        target.id, s.id
                    ));
                }
                Instr::AnyLen { target, source } => {
                    needs_any_len_decl = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_any_len(i128 %v{})\n",
                        target.id, source.id
                    ));
                }
                Instr::TableLen { target, table } => {
                    needs_tbl_len_decl = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_tbl_len(ptr %v{})\n",
                        target.id, table.id
                    ));
                }
                Instr::AnyPack { target, source } => match source {
                    PackRegs::Int(s) => {
                        needs_any_from |= 1;
                        code.push_str(&format!(
                            "  %v{} = call i128 @alm_any_from_int(i64 %v{})\n",
                            target.id, s.id
                        ));
                    }
                    PackRegs::Float(s) => {
                        needs_any_from |= 2;
                        code.push_str(&format!(
                            "  %v{} = call i128 @alm_any_from_float(double %v{})\n",
                            target.id, s.id
                        ));
                    }
                    PackRegs::Bool(s) => {
                        needs_any_from |= 4;
                        code.push_str(&format!(
                            "  %v{t}.bz = zext i1 %v{src} to i8\n  %v{t} = call i128 \
                             @alm_any_from_bool(i8 %v{t}.bz)\n",
                            t = target.id,
                            src = s.id
                        ));
                    }
                    PackRegs::Str(s) => {
                        needs_any_from |= 8;
                        code.push_str(&format!(
                            "  %v{} = call i128 @alm_any_from_str(ptr %v{})\n",
                            target.id, s.id
                        ));
                    }
                },
                Instr::Move(m) => emit_move(m, &mut code),
                Instr::LoadNull { target } => {
                    code.push_str(&format!("  %v{} = inttoptr i64 0 to ptr\n", target.id));
                }
                Instr::BindArgs { target } => {
                    code.push_str(&format!(
                        "  %v{} = getelementptr i8, ptr %args, i64 0\n",
                        target.id
                    ));
                }

                Instr::TableNew {
                    target,
                    elem,
                    flags,
                } => {
                    needs_tbl_new_decl = true;
                    needs_hdr_md = true;

                    code.push_str(&format!(
                        "  %v{} = call ptr @alm_tbl_new(i64 {}, i8 {})\n",
                        target.id,
                        abi::elem_size(elem),
                        flags | (abi::elem_kind_code(elem) << 1)
                    ));
                }
                Instr::TableGet(g) => {
                    emit_cell_get(
                        g,
                        &mut allocas,
                        &mut code,
                        seam_plan.number(block.id, ii),
                        &mut tbl_decls,
                    );
                }
                Instr::TableReserve { table, bound } => {
                    needs_tbl_reserve_decl = true;
                    code.push_str(&format!(
                        "  call void @alm_tbl_reserve(ptr %v{}, i64 %v{})\n",
                        table.id, bound.id
                    ));
                }

                Instr::TableReserveWidened {
                    table,
                    bound,
                    offset,
                } => {
                    needs_tbl_reserve_widened_decl = true;
                    code.push_str(&format!(
                        "  call void @alm_tbl_reserve_widened(ptr %v{}, i64 %v{}, i64 %v{})\n",
                        table.id, bound.id, offset.id
                    ));
                }

                Instr::TableSetFast {
                    table,
                    key,
                    value,
                    attrs,
                    layout,
                    cont,
                } => emit_cell_set_fast(
                    table,
                    key,
                    value,
                    attrs,
                    layout,
                    *cont,
                    &mut allocas,
                    &mut code,
                    seam_plan.number(block.id, ii),
                    &mut needs_hdr_md,
                    &mut tbl_decls,
                ),
                Instr::TableSet {
                    table,
                    key,
                    value,
                    attrs,
                } => emit_cell_set(
                    table,
                    key,
                    value,
                    attrs,
                    &mut allocas,
                    &mut code,
                    seam_plan.number(block.id, ii),
                    &mut tbl_decls,
                ),
                Instr::TableFree { table } => {
                    needs_tbl_free_decl = true;
                    code.push_str(&format!("  call void @alm_tbl_free(ptr %v{})\n", table.id));
                }
                Instr::TableFreeExcept { table, keeps } => {
                    if keeps.len() == 1 {
                        needs_tbl_free_except_decl = true;
                        code.push_str(&format!(
                            "  call void @alm_tbl_free_except(ptr %v{}, ptr %v{})\n",
                            table.id, keeps[0].id
                        ));
                    } else {
                        needs_tbl_free_except_n_decl = true;
                        let f = ks;
                        ks += 1;
                        allocas.push_str(&format!(
                            "  %kf{f} = alloca [{n} x ptr]\n",
                            f = f,
                            n = keeps.len()
                        ));
                        for (i, k) in keeps.iter().enumerate() {
                            code.push_str(&format!(
                                "  store ptr %v{k}, ptr %kf{f}, i64 {i}\n",
                                k = k.id,
                                f = f,
                                i = i
                            ));
                        }
                        code.push_str(&format!(
                            "  call void @alm_tbl_free_except_n(ptr %v{t}, ptr %kf{f}, i64 {n})\n",
                            t = table.id,
                            f = f,
                            n = keeps.len()
                        ));
                    }
                }
                Instr::SysAllocCount { target } => {
                    needs_sys_alloc_count_decl = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @sys_alloc_count()\n",
                        target.id
                    ));
                }
                Instr::SysExecCount { target } => {
                    needs_sys_exec_count_decl = true;
                    code.push_str(&format!("  %v{} = call i64 @sys_exec_count()\n", target.id));
                }
                Instr::AsyncCreate { target, lib } => {
                    needs_coro_decls = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_coro_create(ptr %v{})\n",
                        target.id, lib.id
                    ));
                }
                Instr::AsyncResume {
                    target,
                    handle,
                    args,
                } => {
                    needs_coro_decls = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_coro_resume(i64 %v{}, ptr %v{})\n",
                        target.id, handle.id, args.id
                    ));
                }
                Instr::AsyncYield { target, value } => {
                    needs_coro_decls = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_coro_yield(i64 %v{})\n",
                        target.id, value.id
                    ));
                }
                Instr::AsyncStatus { target, handle } => {
                    needs_coro_decls = true;
                    code.push_str(&format!(
                        "  %v{} = call ptr @alm_coro_status(i64 %v{})\n",
                        target.id, handle.id
                    ));
                }
                Instr::AsyncClose { target, handle } => {
                    needs_coro_decls = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_coro_close(i64 %v{})\n",
                        target.id, handle.id
                    ));
                }
                Instr::FfiLoad { target, path } => {
                    needs_ffi_load_decl = true;
                    code.push_str(&format!(
                        "  %v{} = call ptr @alm_ffi_load(ptr %v{})\n",
                        target.id, path.id
                    ));
                }
                Instr::FfiArgKind { target, lib } => {
                    needs_ffi_arg_kind_decl = true;
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_ffi_arg_kind(ptr %v{})\n",
                        target.id, lib.id
                    ));
                }
                Instr::FfiCall { lib, sym, arg } => {
                    needs_ffi_call_decl = true;
                    let g = match str_pool.get(sym.as_str()) {
                        Some((name, _)) => name.clone(),
                        None => unreachable!("ffi symbol missed by the strtab pre-pass"),
                    };
                    code.push_str(&format!(
                        "  call void @alm_ffi_call(ptr %v{}, ptr {}, ptr %v{})\n",
                        lib.id, g, arg.id
                    ));
                }
                Instr::Add(n) => math_regs(n, "add", "fadd", &mut code),
                Instr::Sub(n) => math_regs(n, "sub", "fsub", &mut code),
                Instr::Mul(n) => math_regs(n, "mul", "fmul", &mut code),
                Instr::Div {
                    target,
                    left,
                    right,
                } => {
                    code.push_str(&format!(
                        "  %v{} = fdiv double %v{}, %v{}\n",
                        target.id, left.id, right.id
                    ));
                }
                Instr::Sitofp { target, source } => {
                    code.push_str(&format!(
                        "  %v{} = sitofp i64 %v{} to double\n",
                        target.id, source.id
                    ));
                }
                Instr::IntDiv(n) => {
                    floor_div_regs(n, &mut code, &mut needs_floor_decl, &mut needs_div_guard)
                }
                Instr::Mod(n) => mod_regs(n, &mut code, &mut needs_div_guard),
                Instr::Neg(u) => neg_regs(u, &mut code),
                Instr::Less(c) => cmp_regs(c, "slt", "olt", &mut code, &mut needs_any_eq_decl),
                Instr::Leq(c) => cmp_regs(c, "sle", "ole", &mut code, &mut needs_any_eq_decl),
                Instr::Geq(c) => cmp_regs(c, "sge", "oge", &mut code, &mut needs_any_eq_decl),
                Instr::Eq(c) => cmp_regs(c, "eq", "oeq", &mut code, &mut needs_any_eq_decl),
                Instr::Not { target, source } => {
                    code.push_str(&format!("  %v{} = xor i1 %v{}, 1\n", target.id, source.id));
                }
                Instr::Phi(PhiRegs::Int { target, args }) => emit_phi(target, args, &mut code),
                Instr::Phi(PhiRegs::Float { target, args }) => emit_phi(target, args, &mut code),
                Instr::Phi(PhiRegs::Bool { target, args }) => emit_phi(target, args, &mut code),
                Instr::Phi(PhiRegs::Ptr { target, args }) => emit_phi(target, args, &mut code),
                Instr::Phi(PhiRegs::Any { target, args }) => emit_phi(target, args, &mut code),
                Instr::Print { operands } => {
                    for (i, (r, ty)) in operands.iter().enumerate() {
                        if i > 0 {
                            code.push_str("  call void @alm_print_sep()\n");
                        }
                        let (r, ty) = (*r, ty);
                        match ty {
                            Ty::Int => {
                                code.push_str(&format!("  call void @alm_print_int(i64 %v{})\n", r))
                            }
                            Ty::Flt => code.push_str(&format!(
                                "  call void @alm_print_float(double %v{})\n",
                                r
                            )),
                            Ty::Bool => {
                                code.push_str(&format!("  call void @alm_print_bool(i1 %v{})\n", r))
                            }
                            Ty::Str => code
                                .push_str(&format!("  call void @alm_print_string(ptr %v{})\n", r)),
                            Ty::Any => {
                                needs_any_print_decl = true;
                                code.push_str(&format!(
                                    "  call void @alm_any_print(i128 %v{})\n",
                                    r
                                ));
                            }
                            Ty::Tbl(_) => {
                                return Err(vec![Diagnostic::ty("tables cannot be printed")]);
                            }
                            Ty::Ffi | Ty::FfiLib | Ty::Async => {
                                return Err(vec![Diagnostic::ty(
                                    "the module surfaces cannot be printed",
                                )]);
                            }
                            Ty::Closure(_) => {
                                return Err(vec![Diagnostic::ty("closures cannot be printed")]);
                            }
                            Ty::Unknown(_) => code.push_str("  call void @alm_print_int(i64 0)\n"),
                            Ty::Pending | Ty::Conflict => {
                                unreachable!("flow state never rides the artifact path")
                            }
                        }
                    }
                    code.push_str("  call void @alm_print_nl()\n");
                }
            }
            if let Some(loc) = block.locs.get(ii).copied().flatten()
                && let Some(d) = &mut dbg
            {
                let node = d.loc_node(loc);
                attach_dbg(&mut code, start, node);
            }
            pending_binds.extend(block.dbg_values.iter().filter(|b| b.after == ii));
        }

        if let Some(Instr::TableSetFast { cont, .. }) = block.instrs.last().map(|i| i.view()) {
            let cont = *cont;
            assert!(
                matches!(block.terminator, Some(Terminator::Jump(b)) if b == cont),
                "a fast store's block must jump to its own continuation — \
                 block {} ends in a fast store but does not jump to b{}",
                block.id,
                cont
            );
            assert!(
                pending_binds.is_empty(),
                "a bind banked past a fast store would emit past its \
                 terminator — block {}",
                block.id
            );
        } else {
            flush_binds(
                &mut code,
                &mut needs_dbg_value_decl,
                &mut dbg,
                &mut pending_binds,
            );
            let term_start = code.len();
            match &block.terminator {
                Some(Terminator::Jump(b)) => code.push_str(&format!("  br label %b{}\n", b)),
                Some(Terminator::Branch {
                    cond,
                    true_block,
                    false_block,
                }) => code.push_str(&format!(
                    "  br i1 %v{}, label %b{}, label %b{}\n",
                    cond.id, true_block, false_block
                )),
                Some(Terminator::Return(val)) => {
                    code.push_str(&format!("  ret ptr %v{}\n", val.id))
                }
                Some(Terminator::Halt) | None => code.push_str("  ret ptr null\n"),
            }
            if let Some(loc) = block.term_loc
                && let Some(d) = &mut dbg
            {
                let node = d.loc_node(loc);
                attach_dbg(&mut code, term_start, node);
            }
        }
    }

    let mut out = String::from(
        "declare void @alm_print_int(i64)\n\
         declare void @alm_print_float(double)\n\
         declare void @alm_print_bool(i1)\n\
         declare void @alm_print_string(ptr)\n\
         declare void @alm_print_sep()\n\
         declare void @alm_print_nl()\n\n\
         ",
    );
    out.push_str(if dbg.is_some() {
        "define ptr @alm_exec(ptr %args) !dbg !5 {\nentry:\n"
    } else {
        "define ptr @alm_exec(ptr %args) {\nentry:\n"
    });
    out.push_str(&allocas);
    out.push_str("  br label %b0\n");
    out.push_str(&code);
    out.push_str("}\n");

    let arg_kind = match program.boundary_elem {
        Some(elem) => elem.kind(),
        None => ALM_ARG_NONE,
    };
    out.push_str(&format!(
        "\ndefine i32 @alm_arg_kind() {{\n\
         entry:\n\
           ret i32 {arg_kind}\n\
         }}\n"
    ));

    let mut needs_exec_main_decl = false;
    if let EntryKind::Exe { args } = program.entry {
        if args {
            out.push_str(&format!(
                "\ndefine i32 @main(i32 %argc, ptr %argv) {{\n\
                 entry:\n\
                   %rc = call i32 @alm_exec_main(i32 %argc, ptr %argv, i32 {arg_kind}, ptr @alm_exec)\n\
                   ret i32 %rc\n\
                 }}\n"
            ));
            needs_exec_main_decl = true;
        } else {
            out.push_str(
                "\ndefine i32 @main() {\n\
                 entry:\n\
                   %r = call ptr @alm_exec(ptr null)\n\
                   call void @alm_tbl_free(ptr %r)\n\
                   ret i32 0\n\
                 }\n",
            );
            needs_tbl_free_decl = true;
        }
    }

    let mut registry = String::new();
    if !str_order.is_empty() {
        let ptrs: Vec<String> = str_order.iter().map(|g| format!("ptr {g}")).collect();
        registry.push_str(&format!(
            "@.alm_strtab = global [{} x ptr] [{}]\n",
            ptrs.len(),
            ptrs.join(", ")
        ));
        registry.push_str(&format!(
            "\ndefine internal void @.alm_strreg() {{\n\
             entry:\n\
               call void @alm_str_register(ptr @.alm_strtab, i64 {})\n\
               ret void\n\
             }}\n\
             @llvm.global_ctors = appending global \
             [1 x {{ i32, ptr, ptr }}] \
             [{{ i32, ptr, ptr }} {{ i32 65535, ptr @.alm_strreg, ptr null }}]\n",
            ptrs.len()
        ));
    }

    let mut head = String::new();
    if needs_floor_decl {
        head.push_str("declare double @llvm.floor.f64(double)\n");
    }
    if needs_tbl_new_decl {
        head.push_str("declare ptr @alm_tbl_new(i64, i8)\n");
    }
    if needs_tbl_reserve_decl {
        head.push_str("declare void @alm_tbl_reserve(ptr, i64)\n");
    }
    if needs_tbl_reserve_widened_decl {
        head.push_str("declare void @alm_tbl_reserve_widened(ptr, i64, i64)\n");
    }
    if needs_tbl_free_decl {
        head.push_str("declare void @alm_tbl_free(ptr)\n");
    }
    if needs_tbl_free_except_decl {
        head.push_str("declare void @alm_tbl_free_except(ptr, ptr)\n");
    }
    if needs_tbl_free_except_n_decl {
        head.push_str("declare void @alm_tbl_free_except_n(ptr, ptr, i64)\n");
    }
    if tbl_decls.get {
        head.push_str("declare void @alm_tbl_get(ptr, i64, ptr, i64)\n");
    }
    if tbl_decls.set {
        head.push_str("declare void @alm_tbl_set(ptr, i64, ptr)\n");
    }
    if tbl_decls.set_row {
        head.push_str("declare void @alm_tbl_set_row(ptr, i64, ptr)\n");
    }
    if tbl_decls.get_any {
        head.push_str("declare i128 @alm_tbl_get_any(ptr, i64)\n");
    }
    if tbl_decls.set_any {
        head.push_str("declare void @alm_tbl_set_any(ptr, i64, i128)\n");
    }
    if tbl_decls.get_skey {
        head.push_str("declare void @alm_tbl_get_skey(ptr, i64, ptr, i64)\n");
    }
    if tbl_decls.set_skey {
        head.push_str("declare void @alm_tbl_set_skey(ptr, i64, ptr)\n");
    }
    if tbl_decls.get_any_skey {
        head.push_str("declare i128 @alm_tbl_get_any_skey(ptr, i64)\n");
    }
    if tbl_decls.set_any_skey {
        head.push_str("declare void @alm_tbl_set_any_skey(ptr, i64, i128)\n");
    }
    if needs_str_len_decl {
        head.push_str("declare i64 @alm_str_len(ptr)\n");
    }
    if needs_str_concat_decl {
        head.push_str("declare ptr @alm_str_concat(ptr, ptr)\n");
    }
    if needs_assert_guard_decl {
        head.push_str("declare void @alm_assert_guard(i64, ptr)\n");
    }
    if needs_error_raise_decl {
        head.push_str("declare void @alm_error_raise(ptr)\n");
    }
    if needs_str_tonumber_decl {
        head.push_str("declare i64 @alm_str_tonumber(ptr)\n");
    }
    if needs_sys_alloc_count_decl {
        head.push_str("declare i64 @sys_alloc_count()\n");
    }
    if needs_sys_exec_count_decl {
        head.push_str("declare i64 @sys_exec_count()\n");
    }
    if needs_coro_decls {
        head.push_str("declare i64 @alm_coro_create(ptr)\n");
        head.push_str("declare i64 @alm_coro_resume(i64, ptr)\n");
        head.push_str("declare i64 @alm_coro_yield(i64)\n");
        head.push_str("declare ptr @alm_coro_status(i64)\n");
        head.push_str("declare i64 @alm_coro_close(i64)\n");
    }
    if needs_ffi_load_decl {
        head.push_str("declare ptr @alm_ffi_load(ptr)\n");
    }
    if needs_ffi_arg_kind_decl {
        head.push_str("declare i64 @alm_ffi_arg_kind(ptr)\n");
    }
    if needs_ffi_call_decl {
        head.push_str("declare void @alm_ffi_call(ptr, ptr, ptr)\n");
    }
    if needs_any_print_decl {
        head.push_str("declare void @alm_any_print(i128)\n");
    }
    if needs_any_eq_decl {
        head.push_str("declare i32 @alm_any_eq(i128, i128)\n");
    }
    if needs_any_len_decl {
        head.push_str("declare i64 @alm_any_len(i128)\n");
    }
    if needs_tbl_len_decl {
        head.push_str("declare i64 @alm_tbl_len(ptr)\n");
    }
    if needs_any_from & 1 != 0 {
        head.push_str("declare i128 @alm_any_from_int(i64)\n");
    }
    if needs_any_from & 2 != 0 {
        head.push_str("declare i128 @alm_any_from_float(double)\n");
    }
    if needs_any_from & 4 != 0 {
        head.push_str("declare i128 @alm_any_from_bool(i8)\n");
    }
    if needs_any_from & 8 != 0 {
        head.push_str("declare i128 @alm_any_from_str(ptr)\n");
    }
    if needs_dbg_value_decl {
        head.push_str("declare void @llvm.dbg.value(metadata, metadata, metadata)\n");
    }
    if needs_div_guard {
        head.push_str("declare void @alm_div_zero_guard(i64)\n");
    }
    if !registry.is_empty() {
        head.push_str("declare void @alm_str_register(ptr, i64)\n");
    }
    if needs_str_key_decl {
        head.push_str("declare i64 @alm_str_key(ptr)\n");
    }
    if needs_exec_main_decl {
        head.push_str("declare i32 @alm_exec_main(i32, ptr, i32, ptr)\n");
    }

    let mut anchor = String::new();
    if matches!(program.entry, EntryKind::Lib) {
        if !needs_tbl_new_decl {
            anchor.push_str("declare ptr @alm_tbl_new(i64, i8)\n");
        }
        if !tbl_decls.set {
            anchor.push_str("declare void @alm_tbl_set(ptr, i64, ptr)\n");
        }
        if !tbl_decls.get {
            anchor.push_str("declare void @alm_tbl_get(ptr, i64, ptr, i64)\n");
        }
        if !needs_tbl_free_decl {
            anchor.push_str("declare void @alm_tbl_free(ptr)\n");
        }
        anchor.push_str(concat!(
            "declare ptr @alm_str_intern(ptr, i64)\n",
            "@.alm_rt_anchor = internal constant [5 x i64] [\n",
            "  i64 ptrtoint (ptr @alm_tbl_new to i64),\n",
            "  i64 ptrtoint (ptr @alm_tbl_set to i64),\n",
            "  i64 ptrtoint (ptr @alm_tbl_get to i64),\n",
            "  i64 ptrtoint (ptr @alm_tbl_free to i64),\n",
            "  i64 ptrtoint (ptr @alm_str_intern to i64)\n",
            "]\n",
            "@llvm.compiler.used = appending global [1 x ptr] [ptr @.alm_rt_anchor], section \"llvm.metadata\"\n",
        ));
    }

    let md = if needs_hdr_md {
        "\n!0 = !{!1}\n\
         !1 = distinct !{!\"alm_table_header\", !2}\n\
         !2 = distinct !{!\"alm_table\"}\n"
            .to_string()
    } else {
        String::new()
    };
    let dbg_tail = dbg.map(|d| d.tail()).unwrap_or_default();
    let ir = format!(
        "{}{}{}{}{}{}{}",
        globals, registry, head, anchor, out, md, dbg_tail
    );
    assert_labels_closed(&ir);
    Ok(ir)
}
