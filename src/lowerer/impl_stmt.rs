use super::collectors::{as_ident, find_moved_names, find_mutated_vars};
use super::*;

impl<'a> IrLowerer<'a> {
    pub(super) fn lower_stmt(&mut self, stmt: &Stmt) -> Result<(), LowerError> {
        self.cur_loc = Some(SourceLoc {
            line: stmt.loc().line,
            col: stmt.loc().col,
        });
        self.env_memos.clear();
        self.cur_stmt = Some(stmt.id());
        match stmt {
            Stmt::LocalDecl { names, exprs, .. } => {
                let mut bindings = Vec::with_capacity(exprs.len());
                for expr in exprs {
                    let target_reg = self.next_reg();
                    let TypedReg { reg, ty } = self.lower_expr(expr, Some(target_reg))?;
                    let layout = self.lookup_layout_for(expr)?;
                    bindings.push((reg, ty, layout));
                }
                while bindings.len() < names.len() {
                    let name = &names[bindings.len()];
                    let ty = self
                        .shape
                        .local_types
                        .get(&(
                            stmt.id(),
                            self.instance_chain
                                .first()
                                .copied()
                                .unwrap_or(InstanceId::ROOT),
                            name.clone(),
                        ))
                        .cloned()
                        .expect(
                            "a bare declaration carries no resolved type — \
                             the checker records every bare declaration's \
                             type before the lowerer reads it",
                        );
                    let reg_id = self.next_reg();
                    let reg = match &ty {
                        Ty::Int => {
                            self.emit(Instruction::LoadInt {
                                target: Reg::new(reg_id),
                                val: 0,
                            });
                            AnyReg::Int(Reg::new(reg_id))
                        }
                        Ty::Flt => {
                            self.emit(Instruction::LoadFloat {
                                target: Reg::new(reg_id),
                                val: 0.0,
                            });
                            AnyReg::Float(Reg::new(reg_id))
                        }
                        Ty::Bool => {
                            self.emit(Instruction::LoadBool {
                                target: Reg::new(reg_id),
                                val: false,
                            });
                            AnyReg::Bool(Reg::new(reg_id))
                        }
                        Ty::Tbl(_) | Ty::Unknown(_) | Ty::Str | Ty::Closure(_) => {
                            self.emit(Instruction::LoadNull {
                                target: Reg::new(reg_id),
                            });
                            AnyReg::Ptr(Reg::new(reg_id))
                        }
                        Ty::Ffi | Ty::FfiLib | Ty::Async => {
                            self.emit(Instruction::LoadNull {
                                target: Reg::new(reg_id),
                            });
                            AnyReg::Ptr(Reg::new(reg_id))
                        }
                        Ty::Any => {
                            self.emit(Instruction::LoadAnyZero {
                                target: Reg::new(reg_id),
                            });
                            AnyReg::Any(Reg::new(reg_id))
                        }
                        Ty::Pending | Ty::Conflict => {
                            unreachable!("flow state never rides the artifact path")
                        }
                    };
                    bindings.push((reg, ty, LayoutVerdict::default()));
                }
                if let Some(names) = self.shape.rebind_frees.get(&stmt.id()) {
                    for (n, keeps) in names {
                        let displaced = self.peek_var(n)?;
                        // Box-is-binding: a cell-backed binding's displaced
                        // value lives in the cell's lane — the rebind's Row
                        // store reclaims it (keeps=&[], sound by the
                        // single-ownership law). Freeing the carrier here
                        // would free the CELL.
                        if displaced.cell.is_some() {
                            continue;
                        }
                        let table = ptr_of(displaced.reg)?;
                        let keep_regs = self.resolve_keeps(keeps)?;
                        if keep_regs.iter().any(|k| k.id == table.id) {
                            continue;
                        }
                        if keep_regs.is_empty() {
                            self.emit(Instruction::TableFree { table });
                        } else {
                            self.emit(Instruction::TableFreeExcept {
                                table,
                                keeps: keep_regs,
                            });
                        }
                    }
                }
                if let Some(arms) = self.shape.arm_rebind_frees.get(&stmt.id()) {
                    for e in arms {
                        self.emit_arm_free(e)?;
                    }
                }
                for (name, (reg, ty, layout)) in names.iter().zip(bindings) {
                    self.declare_var(name.clone(), reg, ty, layout)?;
                }
                self.null_moves_of(stmt)?;
                self.emit_stmt_temp_frees(stmt);
            }
            Stmt::Assignment { name, expr, .. } => {
                if matches!(expr, Expr::Function { .. }) && !self.has_var(name) {
                    let target_reg = self.next_reg();
                    let TypedReg { reg, ty } = self.lower_expr(expr, Some(target_reg))?;
                    let layout = self.lookup_layout_for(expr)?;
                    self.declare_var(name.clone(), reg, ty, layout)?;
                    return Ok(());
                }
                if matches!(expr, Expr::Nil { .. }) {
                    let local = self.peek_var(name)?;
                    // Box-is-binding: a cell-backed binding's release
                    // rides the cell write below — the Row store of the
                    // null lane reclaims the displaced table. The
                    // planned site free would free the CELL.
                    let table_free = self.shape.is_free(stmt) && local.cell.is_none();
                    if table_free {
                        let table = ptr_of(local.reg)?;
                        let keep_regs = self
                            .shape
                            .free_keeps
                            .get(&stmt.id())
                            .map(|ks| self.resolve_keeps(ks))
                            .transpose()?
                            .unwrap_or_default();
                        if keep_regs.iter().any(|k| k.id == table.id) {
                        } else if keep_regs.is_empty() {
                            self.emit(Instruction::TableFree { table });
                        } else {
                            self.emit(Instruction::TableFreeExcept {
                                table,
                                keeps: keep_regs,
                            });
                        }
                    }
                    if let Some(arms) = self.shape.arm_free_sites.get(&stmt.id()) {
                        for e in arms {
                            self.emit_arm_free(e)?;
                        }
                    }
                    let null_reg = self.next_reg();
                    self.emit(Instruction::LoadNull {
                        target: Reg::new(null_reg),
                    });
                    self.update_var(
                        name,
                        AnyReg::Ptr(Reg::new(null_reg)),
                        local.ty.clone(),
                        local.layout,
                    )?;
                    return Ok(());
                }
                let new_reg = self.next_reg();
                let TypedReg {
                    reg: actual_reg,
                    ty,
                } = self.lower_expr(expr, Some(new_reg))?;
                let layout = self.lookup_layout_for(expr)?;
                if let Some(names) = self.shape.rebind_frees.get(&stmt.id()) {
                    for (n, keeps) in names {
                        let displaced = self.peek_var(n)?;
                        // Box-is-binding: same cell veto as the decl's
                        // rebind loop — the displaced value rides the
                        // cell's lane; the Row store reclaims it.
                        if displaced.cell.is_some() {
                            continue;
                        }
                        let table = ptr_of(displaced.reg)?;
                        let keep_regs = self.resolve_keeps(keeps)?;
                        if keep_regs.iter().any(|k| k.id == table.id) {
                            continue;
                        }
                        if keep_regs.is_empty() {
                            self.emit(Instruction::TableFree { table });
                        } else {
                            self.emit(Instruction::TableFreeExcept {
                                table,
                                keeps: keep_regs,
                            });
                        }
                    }
                }
                if let Some(arms) = self.shape.arm_rebind_frees.get(&stmt.id()) {
                    for e in arms {
                        self.emit_arm_free(e)?;
                    }
                }
                // Box-is-binding: the write's one store is
                // update_var — a cell-backed target (the definer's
                // boxed binding or an expansion's face view) stores
                // THE cell; a plain target writes the register.
                self.update_var(name, actual_reg, ty, layout)?;
                self.null_moves_of(stmt)?;
                self.emit_stmt_temp_frees(stmt);
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                let TypedReg { reg: t_any, .. } = self.lower_expr(obj, None)?;
                let t_reg = ptr_of(t_any)?;
                let key = self.lower_index_key(key)?;

                let elig = self.shape.fast_stores.get(&stmt.id());

                if let Some(elig) = elig
                    && elig.row_reserve
                {
                    let (bound, offset) = self
                        .reserves
                        .iter()
                        .rev()
                        .find(|r| r.loop_id == elig.loop_id)
                        .map(|r| (r.bound, r.offset))
                        .expect(
                            "a nested-row store's loop is active — the walk \
                             mints eligibility only inside its loop's body",
                        );
                    self.emit_table_reserve(t_reg, bound, offset);
                }

                let store_elem = self.elem_face_of(obj)?;
                let v_reg = self.lower_expr(value, None)?.reg;
                let v_reg = if matches!(store_elem, Ty::Any) {
                    self.pack_any(v_reg)?
                } else {
                    v_reg
                };

                if let Some(ghosts) = self.shape.store_ghost_keeps.get(&stmt.id()) {
                    let row_ptr = ptr_of(v_reg)?;
                    for &g in ghosts {
                        self.ghost_keeps.insert(g, row_ptr);
                    }
                }

                // The row's ctor-reserve is minted before the store faces
                // (mint-order, zero dynamic flow): the reserve is a plan
                // fact of the row itself, borrowed from the enclosing
                // fill loop's bound, and must run while the row is alive —
                // a refused store reclaims the row inside set_core, so a
                // reserve minted after the face would load the freed
                // header and trip the runtime's poison guard.
                if matches!(value, Expr::TableCtor { .. }) {
                    let reserved = self.reserves.iter().rev().find_map(|r| {
                        self.shape
                            .reserve_plans
                            .get(&r.loop_id)
                            .is_some_and(|p| p.ctor_reserves.contains(&stmt.id()))
                            .then_some((r.bound, r.offset))
                    });
                    if let Some((bound, offset)) = reserved {
                        self.emit_table_reserve(ptr_of(v_reg)?, bound, offset);
                    }
                }

                if elig.is_some() {
                    let TableKey::Int(k) = key else {
                        panic!(
                            "a fast-store fact rides a non-integer key — \
                             the walk mints the fact only for guard-shaped \
                             keys, which lower to the integer lane"
                        );
                    };
                    let layout = self.lookup_layout_for(obj)?;
                    self.table_set_fast(t_reg, k, v_reg, &store_elem, layout)?;
                } else {
                    self.table_set(t_reg, key, v_reg, &store_elem)?;
                }

                self.null_moves_of(stmt)?;
                self.emit_stmt_temp_frees(stmt);
            }
            Stmt::While {
                condition, body, ..
            } => {
                let pre_header = self.current_block;

                let header_block = self.new_block();
                let body_block = self.new_block();
                let exit_block = self.new_block();

                let mut mutated_vars = find_mutated_vars(body, self.shape);
                mutated_vars.extend(find_moved_names(body, self.shape));

                // Cell-backed bindings stay out of the phi machinery:
                // memory is their merge — the cell carries the value
                // across the header, the back edge, and the exits, and
                // every read loads it fresh (the loop-carried phi
                // pattern collapses for them by mem2reg's theorem).
                let mut phi_order: Vec<(String, Local)> = mutated_vars
                    .iter()
                    .filter(|name| {
                        self.holds_value(name)
                            && self.peek_var(name).is_ok_and(|l| l.cell.is_none())
                    })
                    .map(|name| {
                        let local = self.peek_var(name)?;
                        Ok((name.clone(), local))
                    })
                    .collect::<Result<Vec<_>, LowerError>>()?;
                phi_order.sort_by(|(name_a, a), (name_b, b)| {
                    (a.reg.id(), name_a).cmp(&(b.reg.id(), name_b))
                });

                let plan: Option<(String, &ReservePlan)> = match condition {
                    Expr::BinaryOp {
                        op: BinOp::LessThan,
                        left,
                        ..
                    } if as_ident(left).is_some() => {
                        let guard = as_ident(left).expect("guarded by as_ident");
                        self.shape
                            .reserve_plans
                            .get(&stmt.id())
                            .map(|plan| (guard.to_string(), plan))
                    }
                    // C: only a `name < bound` condition carries the
                    // reserve plan seam; every other condition shape
                    // declines
                    _ => None,
                };

                let conv_bound: Option<&Expr> = match condition {
                    Expr::BinaryOp {
                        op: BinOp::LessThan,
                        right: bound_expr,
                        ..
                    } if plan.is_some() => Some(bound_expr),
                    // C: same seam — non-guard conditions have no bound
                    _ => None,
                };
                let mut conv_bound_reg: Option<Reg<Int>> = None;
                let mut reserve_bound_reg: Option<Reg<Int>> = None;
                let mut reserve_offset_reg: Option<Reg<Int>> = None;
                if let (Some((_, plan)), Some(bound_expr)) = (&plan, conv_bound) {
                    let saved_scopes = self.scopes.clone();
                    let TypedReg { reg: b_any, .. } = self.lower_expr(bound_expr, None)?;
                    self.scopes = saved_scopes;
                    let b_reg = int_of(b_any)?;
                    conv_bound_reg = Some(b_reg);
                    // Offset keys reach `bound + K_eff`; the sum is the
                    // runtime's checked add (the widening seam), never
                    // an IR `add` — a wrapped sum would flow into the
                    // reserve as negative, `span_grow` would no-op it,
                    // and the fast stores ahead would write past the
                    // short span. `None` or a claimed 0 keeps the raw
                    // bound: no admitted offset, no widening seam.
                    reserve_bound_reg = Some(b_reg);
                    if let Some(off) = plan.key_offset.filter(|off| *off != 0) {
                        let k_reg = self.next_reg();
                        self.emit(Instruction::LoadInt {
                            target: Reg::new(k_reg),
                            val: off,
                        });
                        reserve_offset_reg = Some(Reg::new(k_reg));
                    }
                    for name in &plan.pre_header {
                        // The second-writer contract's consumption
                        // side: the mint over this name already
                        // reserved — no second TableReserve here.
                        if plan.pre_satisfied.contains(name) {
                            continue;
                        }
                        let t_reg = ptr_of(self.read_var(name)?.reg)?;
                        self.emit_table_reserve(t_reg, b_reg, reserve_offset_reg);
                    }
                    self.emit_cond_temp_frees(stmt);
                }

                let mut phis: Vec<(String, RegId, LayoutVerdict)> = Vec::new();

                self.terminate(Terminator::Jump(header_block));
                self.current_block = header_block;

                for (var, pre_loop_local) in phi_order {
                    let phi_reg = self.next_reg();
                    let phi = phi_of(
                        repr_of(&pre_loop_local.ty),
                        phi_reg,
                        vec![(pre_header, pre_loop_local.reg)],
                    )?;
                    self.emit(Instruction::Phi(phi));
                    self.update_var(
                        &var,
                        repr_of(&pre_loop_local.ty).reg(phi_reg),
                        pre_loop_local.ty.clone(),
                        pre_loop_local.layout,
                    )?;
                    phis.push((var, phi_reg, pre_loop_local.layout));
                }

                let cond_reg = if let (Some((guard, _)), Some(b_reg)) = (&plan, conv_bound_reg) {
                    let g_reg = int_of(self.read_var(guard)?.reg)?;
                    let c_reg = self.next_reg();
                    self.cmp3(Instruction::Less, c_reg, g_reg, b_reg);
                    Reg::new(c_reg)
                } else {
                    let r = bool_of(self.lower_expr(condition, None)?.reg)?;
                    self.emit_cond_temp_frees(stmt);
                    r
                };
                self.terminate(Terminator::Branch {
                    cond: cond_reg,
                    true_block: body_block,
                    false_block: exit_block,
                });

                if let Some((_, plan)) = &plan {
                    let bound = reserve_bound_reg.expect(
                        "a planned loop lowered its bound in the pre-header — \
                         the plan's presence implies the condition's right \
                         operand was lowered",
                    );
                    for name in &plan.nested {
                        let local = self.read_var(name)?;
                        self.emit_table_reserve(ptr_of(local.reg)?, bound, reserve_offset_reg);
                    }
                    self.reserves.push(ActiveReserve {
                        loop_id: stmt.id(),
                        bound,
                        offset: reserve_offset_reg,
                    });
                }

                self.break_ctxs.push(BreakCtx {
                    exit_block,
                    phi_vars: phis.iter().map(|(v, _, _)| v.clone()).collect(),
                    breaks: Vec::new(),
                    scope_base: self.scope_cells.len(),
                });
                self.current_block = body_block;
                self.in_block(|an| {
                    for s in body {
                        an.lower_stmt(s)?;
                    }
                    an.emit_scope_frees((stmt.id(), 0))
                })?;
                if plan.is_some() {
                    self.reserves.pop();
                }
                let break_ctx = self
                    .break_ctxs
                    .pop()
                    .expect("while lowered its body with the BreakCtx pushed");

                let end_of_body = self.current_block;
                self.terminate(Terminator::Jump(header_block));

                for (var, phi_reg, _) in &phis {
                    let back_edge_local = self.read_var(var)?;
                    for instr in &mut self.blocks[header_block].instrs {
                        if let Instruction::Phi(phi) = instr
                            && phi.target_id() == *phi_reg
                        {
                            phi_push(phi, end_of_body, back_edge_local.reg)?;
                            break;
                        }
                    }
                }

                for (var, phi_reg, pre_layout) in &phis {
                    let local = self.read_var(var)?;
                    let layout = pre_layout.join(local.layout);
                    let repr = repr_of(&local.ty);
                    self.update_var(var, repr.reg(*phi_reg), local.ty.clone(), layout)?;
                }

                self.current_block = exit_block;

                if !break_ctx.breaks.is_empty() {
                    for (i, (var, phi_reg, pre_layout)) in phis.iter().enumerate() {
                        let local = self.read_var(var)?;
                        let repr = repr_of(&local.ty);
                        let mut args = Vec::with_capacity(1 + break_ctx.breaks.len());
                        args.push((header_block, repr.reg(*phi_reg)));
                        let mut layout = pre_layout.join(local.layout);
                        for (brk_block, snap) in &break_ctx.breaks {
                            args.push((*brk_block, snap[i].reg));
                            layout = layout.join(snap[i].layout);
                        }
                        let exit_phi = self.next_reg();
                        let phi = phi_of(repr, exit_phi, args)?;
                        self.emit(Instruction::Phi(phi));
                        self.update_var(var, repr.reg(exit_phi), local.ty.clone(), layout)?;
                    }
                }
            }
            Stmt::Do { body, .. } => self.in_do(|an| -> Result<(), LowerError> {
                for s in body {
                    an.lower_stmt(s)?;
                }
                an.emit_scope_frees((stmt.id(), 0))
            })?,

            Stmt::Print { exprs, .. } => {
                let mut operands = Vec::new();
                for e in exprs {
                    let TypedReg { reg: r, ty } = self.lower_expr(e, None)?;
                    operands.push((r.id(), ty));
                }
                self.emit(Instruction::Print { operands });
                self.emit_stmt_temp_frees(stmt);
            }
            Stmt::Expr { expr, .. } => {
                self.lower_expr(expr, None)?;
                self.emit_stmt_temp_frees(stmt);
            }
            Stmt::Break { .. } => {
                if let Some(&top) = self.instance_chain.last()
                    && self.break_ctxs.len() <= self.shape.instances[&top].break_base
                {
                    panic!(
                        "'break' crossing an expansion boundary — a break \
                         inside an expansion binds only a loop of its own \
                         body (the checker's scoping), and the lowerer \
                         rides the same instance chain",
                    );
                }
                let phi_vars = self
                    .break_ctxs
                    .last()
                    .expect(
                        "a break always sits in its own loop's ctx — the \
                         checker refuses a break outside any loop at \
                         check time",
                    )
                    .phi_vars
                    .clone();
                let mut snap = Vec::with_capacity(phi_vars.len());
                for var in &phi_vars {
                    snap.push(self.read_var(var)?);
                }
                let frees = self
                    .shape
                    .break_path_frees
                    .get(&stmt.id())
                    .cloned()
                    .unwrap_or_default();
                self.emit_frees(&frees)?;
                self.emit_stmt_temp_frees(stmt);
                let scope_base = self.break_ctxs.last().expect("checked above").scope_base;
                // The break edge crosses the loop body's scopes; the
                // pop's cell frees ride the back edge after the jump.
                // Carry the crossed cells here — the box-analog of the
                // break_path_frees, for the boxes the analyzer cannot
                // name (leak_contract/p13). Path-exclusive with the
                // pop: the breaking trip leaves before the back edge,
                // so each execution frees exactly once.
                self.emit_break_edge_cell_frees(scope_base);
                let ctx = self.break_ctxs.last_mut().expect("checked above");
                let exit_block = ctx.exit_block;
                ctx.breaks.push((self.current_block, snap));
                self.terminate(Terminator::Jump(exit_block));
                self.current_block = self.new_block();
            }
            Stmt::Return { value, .. } => {
                let boundary = matches!(
                    self.return_ctxs.last().map(|ctx| &ctx.kind),
                    Some(ReturnKind::Boundary)
                );
                let val_reg = if boundary {
                    match value {
                        None | Some(Expr::Nil { .. }) => {
                            let r = self.next_reg();
                            self.emit(Instruction::LoadNull {
                                target: Reg::new(r),
                            });
                            AnyReg::Ptr(Reg::new(r))
                        }
                        Some(expr) => {
                            let TypedReg { reg, .. } = self.lower_expr(expr, None)?;
                            AnyReg::Ptr(ptr_of(reg)?)
                        }
                    }
                } else {
                    match value {
                        Some(expr) if !matches!(expr, Expr::Nil { .. }) => {
                            self.lower_expr(expr, None)?.reg
                        }
                        _ => {
                            panic!(
                                "an internal 'return' without a value — every \
                                 inlined body carries a valued return on \
                                 every path (the checker's R15 gate)",
                            );
                        }
                    }
                };
                let exit = match self.return_ctxs.last_mut().unwrap().exit {
                    Some(exit) => exit,
                    None => {
                        let exit = self.new_block();
                        self.return_ctxs.last_mut().unwrap().exit = Some(exit);
                        exit
                    }
                };
                self.return_ctxs
                    .last_mut()
                    .unwrap()
                    .args
                    .push((self.current_block, val_reg));
                let keep_frees = self
                    .shape
                    .ret_path_keep_frees
                    .get(&stmt.id())
                    .cloned()
                    .unwrap_or_default();
                let keep_temps = self
                    .shape
                    .ret_path_keep_temps
                    .get(&stmt.id())
                    .cloned()
                    .unwrap_or_default();
                if (!keep_frees.is_empty() || !keep_temps.is_empty())
                    && let Ok(keep) = ptr_of(val_reg)
                {
                    for f in &keep_frees {
                        let carrier = self.read_var(&f.carrier)?;
                        let table = ptr_of(carrier.reg)?;
                        if table.id == keep.id {
                            continue;
                        }
                        let mut keeps = vec![keep];
                        keeps.extend(self.resolve_keeps(&f.keeps)?);
                        keeps.sort_unstable_by_key(|k| k.id);
                        keeps.dedup_by_key(|k| k.id);
                        if keeps.iter().any(|k| k.id == table.id) {
                            continue;
                        }
                        self.emit(Instruction::TableFreeExcept { table, keeps });
                    }
                    let mut regs: Vec<Reg<Ptr>> = keep_temps
                        .iter()
                        .filter_map(|site| self.handles.site_regs.get(site).map(|(reg, _)| *reg))
                        .collect();
                    regs.sort_unstable_by_key(|reg| reg.id);
                    regs.dedup_by_key(|reg| reg.id);
                    for reg in regs.into_iter().rev() {
                        self.emit(Instruction::TableFreeExcept {
                            table: reg,
                            keeps: vec![keep],
                        });
                    }
                }
                let frees = self
                    .shape
                    .ret_path_frees
                    .get(&stmt.id())
                    .cloned()
                    .unwrap_or_default();
                self.emit_frees(&frees)?;
                self.emit_stmt_temp_frees(stmt);
                self.null_moves_of(stmt)?;
                if boundary {
                    // The root drain rides the fall-through tail only;
                    // this return leaves the chunk here, so it drains
                    // what THIS path minted (leak_contract/p1, p8).
                    self.emit_return_path_drain();
                } else {
                    // The expansion's return edge crosses the body's
                    // scopes; the pop's cell frees ride the dead
                    // continuation after the terminated block. Carry
                    // the crossed cells here — the box-analog of
                    // ret_path_frees, for the boxes the analyzer
                    // cannot name (leak_contract/p4a).
                    self.emit_crossed_cell_frees();
                }
                self.terminate(Terminator::Jump(exit));
                self.current_block = self.new_block();
            }
            Stmt::If {
                condition,
                then_body,
                else_body,
                ..
            } => {
                let cond_reg = bool_of(self.lower_expr(condition, None)?.reg)?;
                self.emit_cond_temp_frees(stmt);

                let then_block = self.new_block();
                let else_block = self.new_block();
                let join_block = self.new_block();

                self.terminate(Terminator::Branch {
                    cond: cond_reg,
                    true_block: then_block,
                    false_block: else_block,
                });

                let mut mutated = find_mutated_vars(then_body, self.shape);
                mutated.extend(find_mutated_vars(else_body, self.shape));
                mutated.extend(find_moved_names(then_body, self.shape));
                mutated.extend(find_moved_names(else_body, self.shape));
                // Cell-backed bindings stay out of the join phi: the
                // cell IS the merge — whichever arm stored last, the
                // post-join read loads it (memory is the merge).
                let mutated: Vec<String> = mutated
                    .into_iter()
                    .filter(|name| {
                        self.holds_value(name)
                            && self.peek_var(name).is_ok_and(|l| l.cell.is_none())
                    })
                    .collect();

                let mut phi_order: Vec<(String, RegId)> = mutated
                    .into_iter()
                    .map(|name| {
                        let local = self.peek_var(&name)?;
                        Ok((name, local.reg.id()))
                    })
                    .collect::<Result<Vec<_>, LowerError>>()?;
                phi_order.sort_by(|(name_a, a), (name_b, b)| (a, name_a).cmp(&(b, name_b)));

                let snapshot = self.scopes.clone();

                self.current_block = then_block;
                self.in_block(|an| {
                    for s in then_body {
                        an.lower_stmt(s)?;
                    }
                    an.emit_scope_frees((stmt.id(), 0))
                })?;
                let then_end = self.current_block;
                let then_regs: Vec<(String, AnyReg, Ty, LayoutVerdict)> = phi_order
                    .iter()
                    .map(|(name, _)| {
                        let local = self.read_var(name)?;
                        Ok((name.clone(), local.reg, local.ty, local.layout))
                    })
                    .collect::<Result<Vec<_>, LowerError>>()?;
                let mut then_tag: Option<Reg<Bool>> = None;
                if self.shape.join_tags.contains_key(&stmt.id()) {
                    let r = self.next_reg();
                    self.emit(Instruction::LoadBool {
                        target: Reg::new(r),
                        val: true,
                    });
                    then_tag = Some(Reg::new(r));
                }
                self.terminate(Terminator::Jump(join_block));

                self.scopes = snapshot;
                self.current_block = else_block;
                self.in_block(|an| {
                    for s in else_body {
                        an.lower_stmt(s)?;
                    }
                    an.emit_scope_frees((stmt.id(), 1))
                })?;
                let else_end = self.current_block;
                let else_regs: Vec<(String, AnyReg, Ty, LayoutVerdict)> = phi_order
                    .iter()
                    .map(|(name, _)| {
                        let local = self.read_var(name)?;
                        Ok((name.clone(), local.reg, local.ty, local.layout))
                    })
                    .collect::<Result<Vec<_>, LowerError>>()?;
                let mut else_tag: Option<Reg<Bool>> = None;
                if self.shape.join_tags.contains_key(&stmt.id()) {
                    let r = self.next_reg();
                    self.emit(Instruction::LoadBool {
                        target: Reg::new(r),
                        val: false,
                    });
                    else_tag = Some(Reg::new(r));
                }
                self.terminate(Terminator::Jump(join_block));

                self.current_block = join_block;
                if let (Some(t), Some(e)) = (then_tag, else_tag) {
                    let tag_reg = self.next_reg();
                    let phi = phi_of(
                        RegKind::Bool,
                        tag_reg,
                        vec![(then_end, AnyReg::Bool(t)), (else_end, AnyReg::Bool(e))],
                    )?;
                    self.emit(Instruction::Phi(phi));
                    self.if_tag_regs.insert(stmt.id(), Reg::new(tag_reg));
                }
                for (i, (name, _)) in phi_order.iter().enumerate() {
                    let phi_reg = self.next_reg();
                    let ty = join_phi_ty(&then_regs[i].2, &else_regs[i].2);
                    let joined = repr_of(&ty);
                    let layout = then_regs[i].3.join(else_regs[i].3);
                    let phi = phi_of(
                        joined,
                        phi_reg,
                        vec![(then_end, then_regs[i].1), (else_end, else_regs[i].1)],
                    )?;
                    self.emit(Instruction::Phi(phi));
                    self.update_var(name, joined.reg(phi_reg), ty, layout)?;
                }
            }
        }
        Ok(())
    }
}
