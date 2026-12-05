//! The arithmetic, comparison and phi emitters. Every payload type
//! they match comes from `crate::ir`.

use crate::backend::decls::{SymId, Used};
use crate::ir::{BlockId, Bool, CmpRegs, NumRegs, NumRegsRhs, Reg, Repr, UnaryNum};

pub(super) fn math_regs(n: &NumRegs, int_op: &str, flt_op: &str, code: &mut String) {
    match n {
        NumRegs::Int {
            target,
            left,
            right,
        } => math_op(target, left, right, int_op, flt_op, code),
        NumRegs::Float {
            target,
            left,
            right,
        } => math_op(target, left, right, int_op, flt_op, code),
    }
}

pub(super) fn floor_div_regs(n: &NumRegsRhs, code: &mut String, decls: &mut Used) {
    match n {
        NumRegsRhs::Int {
            target,
            left,
            right,
            rhs_const,
        } => floor_div_op(target, left, right, code, decls, *rhs_const),
        NumRegsRhs::Float {
            target,
            left,
            right,
            rhs_const,
        } => floor_div_op(target, left, right, code, decls, *rhs_const),
    }
}

pub(super) fn mod_regs(n: &NumRegsRhs, code: &mut String, decls: &mut Used) {
    match n {
        NumRegsRhs::Int {
            target,
            left,
            right,
            rhs_const,
        } => mod_op(target, left, right, code, decls, *rhs_const),
        NumRegsRhs::Float {
            target,
            left,
            right,
            rhs_const,
        } => mod_op(target, left, right, code, decls, *rhs_const),
    }
}

pub(super) fn neg_regs(u: &UnaryNum, code: &mut String) {
    match u {
        UnaryNum::Int { target, source } => neg_op(target, source, code),
        UnaryNum::Float { target, source } => neg_op(target, source, code),
    }
}

pub(super) fn cmp_regs(
    c: &CmpRegs,
    int_cond: &str,
    flt_cond: &str,
    code: &mut String,
    decls: &mut Used,
) {
    match c {
        CmpRegs::Int {
            target,
            left,
            right,
        } => cmp_op(target, left, right, int_cond, flt_cond, code),
        CmpRegs::Float {
            target,
            left,
            right,
        } => cmp_op(target, left, right, int_cond, flt_cond, code),
        CmpRegs::Bool {
            target,
            left,
            right,
        } => cmp_op(target, left, right, int_cond, flt_cond, code),
        CmpRegs::Str {
            target,
            left,
            right,
        } => cmp_op(target, left, right, int_cond, flt_cond, code),
        CmpRegs::Ptr {
            target,
            left,
            right,
        } => cmp_op(target, left, right, int_cond, flt_cond, code),
        CmpRegs::Any {
            target,
            left,
            right,
        } => {
            decls.need(SymId::AnyEq);
            code.push_str(&format!(
                "  %a{}.eq = call i32 @alm_any_eq(i128 %v{}, i128 %v{})\n\
                   %v{} = icmp ne i32 %a{}.eq, 0\n",
                target.id, left.id, right.id, target.id, target.id
            ));
        }
    }
}

pub(super) fn emit_phi<R: Repr>(target: &Reg<R>, args: &[(BlockId, Reg<R>)], code: &mut String) {
    let pairs: Vec<String> = args
        .iter()
        .map(|(b, r)| format!("[ %v{}, %b{} ]", r.id, b))
        .collect();
    code.push_str(&format!(
        "  %v{} = phi {} {}\n",
        target.id,
        R::llvm(),
        pairs.join(", ")
    ));
}

fn math_op<N: Repr>(
    target: &Reg<N>,
    left: &Reg<N>,
    right: &Reg<N>,
    int_op: &str,
    flt_op: &str,
    code: &mut String,
) {
    if N::IS_FLOAT {
        code.push_str(&format!(
            "  %v{} = {} double %v{}, %v{}\n",
            target.id, flt_op, left.id, right.id
        ));
    } else {
        code.push_str(&format!(
            "  %v{} = {} i64 %v{}, %v{}\n",
            target.id, int_op, left.id, right.id
        ));
    }
}

fn neg_op<N: Repr>(target: &Reg<N>, source: &Reg<N>, code: &mut String) {
    if N::IS_FLOAT {
        code.push_str(&format!(
            "  %v{} = fneg double %v{}\n",
            target.id, source.id
        ));
    } else {
        code.push_str(&format!("  %v{} = sub i64 0, %v{}\n", target.id, source.id));
    }
}

#[allow(clippy::too_many_arguments)]
fn floor_div_op<N: Repr>(
    target: &Reg<N>,
    left: &Reg<N>,
    right: &Reg<N>,
    code: &mut String,
    decls: &mut Used,
    rhs_const: Option<i64>,
) {
    if N::IS_FLOAT {
        decls.need(SymId::Floor);
        code.push_str(&format!(
            "  %t{}.0 = fdiv double %v{}, %v{}\n",
            target.id, left.id, right.id
        ));
        code.push_str(&format!(
            "  %v{} = call double @llvm.floor.f64(double %t{}.0)\n",
            target.id, target.id
        ));
    } else if matches!(rhs_const, Some(-1)) {
        // F22a: a constant `-1` divisor never reaches `sdiv` —
        // `INT64_MIN // -1` would trap. The floor of `x / -1` is the
        // wrapping negation of the dividend, exact for every value
        // (`INT64_MIN` wraps to itself).
        code.push_str(&format!("  %v{} = sub i64 0, %v{}\n", target.id, left.id));
    } else if matches!(rhs_const, Some(1)) {
        // The carve's table (D5 = b): a constant `1` divisor is the
        // dividend — `sdiv` by 1 is a no-op paying the whole fixup
        // chain for it. The move spelling is the same in both div
        // modes; only the guard below is runtime-only.
        N::emit_move(target, left, code);
    } else {
        let divsr: String = match rhs_const {
            Some(k) if k != 0 => format!("%v{right}", right = right.id),
            _ => {
                decls.need(SymId::DivZeroGuard);
                code.push_str(&format!(
                    "  call void @alm_div_zero_guard(i64 %v{})\n",
                    right.id
                ));
                code.push_str(&format!(
                    "  %t{}.g0 = icmp eq i64 %v{}, -1\n",
                    target.id, right.id
                ));
                code.push_str(&format!(
                    "  %t{}.g1 = select i1 %t{}.g0, i64 1, i64 %v{}\n",
                    target.id, target.id, right.id
                ));
                format!("%t{target}.g1", target = target.id)
            }
        };
        code.push_str(&format!(
            "  %t{}.0 = sdiv i64 %v{}, {}\n",
            target.id, left.id, divsr
        ));
        code.push_str(&format!(
            "  %t{}.1 = srem i64 %v{}, {}\n",
            target.id, left.id, divsr
        ));
        code.push_str(&format!(
            "  %t{}.2 = icmp ne i64 %t{}.1, 0\n",
            target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.3 = xor i64 %v{}, %v{}\n",
            target.id, left.id, right.id
        ));
        code.push_str(&format!(
            "  %t{}.4 = icmp slt i64 %t{}.3, 0\n",
            target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.5 = and i1 %t{}.2, %t{}.4\n",
            target.id, target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.6 = sub i64 %t{}.0, 1\n",
            target.id, target.id
        ));
        if matches!(rhs_const, Some(k) if k != 0) {
            // The constant-divisor path has no `%tN.g0` to select on:
            // the floored quotient is the answer, byte-identical to the
            // pre-guard shape. A constant `-1` never lands here — the
            // F22a arm above answers it with the wrapping negation.
            code.push_str(&format!(
                "  %v{} = select i1 %t{}.5, i64 %t{}.6, i64 %t{}.0\n",
                target.id, target.id, target.id, target.id
            ));
        } else {
            // The guarded path divided by the substituted `1` whenever
            // the divisor was `-1`, so the floored quotient is `+x`;
            // Lua 5.4's own shape (`luaV_idiv`) answers the wrapping
            // negation for `n == -1` — `INT64_MIN` wraps to itself.
            code.push_str(&format!(
                "  %t{}.7 = select i1 %t{}.5, i64 %t{}.6, i64 %t{}.0\n",
                target.id, target.id, target.id, target.id
            ));
            code.push_str(&format!(
                "  %t{}.8 = sub i64 0, %t{}.7\n",
                target.id, target.id
            ));
            code.push_str(&format!(
                "  %v{} = select i1 %t{}.g0, i64 %t{}.8, i64 %t{}.7\n",
                target.id, target.id, target.id, target.id
            ));
        }
    }
}

fn mod_op<N: Repr>(
    target: &Reg<N>,
    left: &Reg<N>,
    right: &Reg<N>,
    code: &mut String,
    decls: &mut Used,
    rhs_const: Option<i64>,
) {
    if N::IS_FLOAT {
        code.push_str(&format!(
            "  %t{}.0 = frem double %v{}, %v{}\n",
            target.id, left.id, right.id
        ));
        code.push_str(&format!(
            "  %t{}.1 = fcmp ogt double %t{}.0, 0.0\n",
            target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.2 = fcmp olt double %v{}, 0.0\n",
            target.id, right.id
        ));
        code.push_str(&format!(
            "  %t{}.3 = and i1 %t{}.1, %t{}.2\n",
            target.id, target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.4 = fcmp olt double %t{}.0, 0.0\n",
            target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.5 = fcmp ogt double %v{}, 0.0\n",
            target.id, right.id
        ));
        code.push_str(&format!(
            "  %t{}.6 = and i1 %t{}.4, %t{}.5\n",
            target.id, target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.7 = or i1 %t{}.3, %t{}.6\n",
            target.id, target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.8 = fadd double %t{}.0, %v{}\n",
            target.id, target.id, right.id
        ));
        code.push_str(&format!(
            "  %v{} = select i1 %t{}.7, double %t{}.8, double %t{}.0\n",
            target.id, target.id, target.id, target.id
        ));
    } else if matches!(rhs_const, Some(-1)) {
        // F22a: `x % -1` is `0` for every dividend (`INT64_MIN`
        // included) — the constant is minted directly, spelled the way
        // `LoadInt` mints a constant, and no `srem` by `-1` is ever
        // emitted.
        code.push_str(&format!("  %v{} = add i64 0, 0\n", target.id));
    } else {
        let divsr: String = match rhs_const {
            Some(k) if k != 0 => format!("%v{right}", right = right.id),
            _ => {
                decls.need(SymId::DivZeroGuard);
                code.push_str(&format!(
                    "  call void @alm_div_zero_guard(i64 %v{})\n",
                    right.id
                ));
                code.push_str(&format!(
                    "  %t{}.g0 = icmp eq i64 %v{}, -1\n",
                    target.id, right.id
                ));
                code.push_str(&format!(
                    "  %t{}.g1 = select i1 %t{}.g0, i64 1, i64 %v{}\n",
                    target.id, target.id, right.id
                ));
                format!("%t{target}.g1", target = target.id)
            }
        };
        code.push_str(&format!(
            "  %t{}.0 = srem i64 %v{}, {}\n",
            target.id, left.id, divsr
        ));
        code.push_str(&format!(
            "  %t{}.1 = icmp ne i64 %t{}.0, 0\n",
            target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.2 = xor i64 %t{}.0, %v{}\n",
            target.id, target.id, right.id
        ));
        code.push_str(&format!(
            "  %t{}.3 = icmp slt i64 %t{}.2, 0\n",
            target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.4 = and i1 %t{}.1, %t{}.3\n",
            target.id, target.id, target.id
        ));
        code.push_str(&format!(
            "  %t{}.5 = add i64 %t{}.0, %v{}\n",
            target.id, target.id, right.id
        ));
        code.push_str(&format!(
            "  %v{} = select i1 %t{}.4, i64 %t{}.5, i64 %t{}.0\n",
            target.id, target.id, target.id, target.id
        ));
    }
}

fn cmp_op<T: Repr>(
    target: &Reg<Bool>,
    left: &Reg<T>,
    right: &Reg<T>,
    int_cond: &str,
    flt_cond: &str,
    code: &mut String,
) {
    if T::IS_FLOAT {
        code.push_str(&format!(
            "  %v{} = fcmp {} double %v{}, %v{}\n",
            target.id, flt_cond, left.id, right.id
        ));
    } else {
        code.push_str(&format!(
            "  %v{} = icmp {} {} %v{}, %v{}\n",
            target.id,
            int_cond,
            T::llvm(),
            left.id,
            right.id
        ));
    }
}
