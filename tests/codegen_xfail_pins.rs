//! End-to-end `known_lease/*` xfail pins for the codegen defects
//! surfaced during the G4 verification pass (HEAD `22f87b7`).
//!
//! Each test runs the compiler outside `xfail` so a missing binary,
//! compiler panic, or unexpected early refusal fails loudly; only the
//! assertion of the fixed behaviour sits inside `common::xfail`. When
//! an agent lands a fix, `cargo test` fails loudly naming the lease —
//! retire the lease, promote a corpus case if the chosen surface law
//! wants one, and relock/bless on that card.
//!
//! Every lease was proven to have failure power before it landed: the
//! candidate fix applied in a scratch build turned exactly its own
//! lease red with the "defect is fixed" message.
//!
//! Why leases here instead of corpus `-- XFAIL:` cases today:
//! `reset.lua` aborts lockdown on any positive case that fails Clang
//! assembly (the `table-free-except-n` arm and the float-literal
//! arms), and adding runtime-failing corpus cases moves `LOCK_CENSUS`
//! plus five census files and `lock/.origin` before the surface policy
//! for math edge cases is decided.

mod common;

use common::{alm_bin_beside_tests, xfail};
use std::process::{Command, Output};

fn run_alm(tag: &str, args: &[&str], source: &str) -> Output {
    let dir =
        std::env::temp_dir().join(format!("alm_codegen_xfail_{}_{}", std::process::id(), tag));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("scratch dir");
    let src_path = dir.join("prog.lua");
    std::fs::write(&src_path, source).expect("write scratch program");

    let mut cmd = Command::new(alm_bin_beside_tests());
    cmd.current_dir(&dir)
        .env_remove("LD_LIBRARY_PATH")
        .env_remove("ALM_OMNI")
        .env_remove("ALM_OMNI_STRICT");
    for arg in args {
        cmd.arg(arg);
    }
    cmd.arg(&src_path);
    let out = cmd.output().expect("the alm binary runs");
    let _ = std::fs::remove_dir_all(&dir);
    out
}

fn compile_and_run(tag: &str, source: &str) -> Output {
    run_alm(tag, &["-o", "libalm_out.so"], source)
}

fn dump_llvm(tag: &str, source: &str) -> Output {
    run_alm(tag, &["--dump-llvm"], source)
}

fn stdout_lines(out: &Output) -> Vec<String> {
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| !l.starts_with("Success!") && !l.starts_with("[alm host]"))
        .map(ToOwned::to_owned)
        .collect()
}

/// The harness outside a lease: the program must still compile and run
/// cleanly today, so a lease can only go red through its own body.
fn assert_clean_build(tag: &str, source: &str) -> Output {
    let out = compile_and_run(tag, source);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "the program must still compile and run cleanly today: {stderr}"
    );
    assert!(
        !stderr.contains("alm leak error:"),
        "the program leaked today: {stderr}"
    );
    out
}

/// `src/backend/ops.rs` (`floor_div_op`): the `-1` overflow guard
/// substitutes `divsr = 1` for `right == -1` and runs `sdiv left, 1`
/// without negating the quotient, so every `x // -1` (literal or
/// dynamic) silently returns `+x` instead of `-x`. (`INT64_MIN // -1`
/// only matches Lua 5.4 by accident because wrapping `-MIN == MIN`.)
#[test]
fn lease_floor_div_neg1_returns_wrong_sign() {
    let source = "\
local y = 0 - 1
print(5 // y, -5 // y, 5 // -1, -5 // -1)
";
    let out = assert_clean_build("floor_div_neg1", source);
    let lines = stdout_lines(&out);
    xfail("floor-div-neg1-sign", move || {
        assert_eq!(
            lines,
            vec!["-5\t5\t-5\t5".to_string()],
            "floor division by -1 must negate the quotient"
        );
    });
}

/// `src/ir/reg.rs` (`Float::emit_move`): copying a float emits
/// `fadd double %src, 0.0`, which under IEEE-754 turns `-0.0` into
/// `+0.0` (`-0.0 + 0.0 == +0.0`), flipping `1.0 / y` from `-inf` to
/// `inf`. (`fadd double %src, -0.0` preserves the sign bit.)
#[test]
fn lease_float_move_destroys_neg_zero() {
    let source = "\
local x = -1.0 * 0.0
local y = x
print(1.0 / x, 1.0 / y)
";
    let out = assert_clean_build("float_move_neg0", source);
    let lines = stdout_lines(&out);
    assert_eq!(lines.len(), 1, "expected one output line: {lines:?}");
    assert!(
        lines[0].starts_with("-inf\t"),
        "precondition: `x = -1.0 * 0.0` must still produce -0.0 before the move, got {:?}",
        lines[0]
    );
    xfail("float-move-drops-neg-zero", move || {
        assert_eq!(
            lines,
            vec!["-inf\t-inf".to_string()],
            "moving a float local must preserve -0.0"
        );
    });
}

/// `src/backend/ops.rs` (`neg_op`): unary float negation emits
/// `fsub double 0.0, %v` rather than `fneg double %v`, so `-0.0`
/// evaluates to `0.0 - 0.0 = +0.0` and `1.0 / (-0.0)` prints `inf`
/// instead of `-inf`.
#[test]
fn lease_float_neg_zero_fsub() {
    let source = "print(1.0 / (-0.0))\n";
    let out = assert_clean_build("float_neg_zero_fsub", source);
    let lines = stdout_lines(&out);
    xfail("float-neg-zero-fsub", move || {
        assert_eq!(
            lines,
            vec!["-inf".to_string()],
            "unary negation of 0.0 must produce -0.0"
        );
    });
}

/// `src/backend/mod.rs` (`Instr::TableFreeExcept`, `keeps.len() >= 2`):
/// emits `store ptr %v{k}, ptr %kf{f}, i64 {i}` without a GEP, which
/// Clang rejects (`error: expected metadata or 'align'`). Note: when
/// fixed to emit GEP + store, `tests/common/skeleton.rs`'s `%kfN`
/// resolver must follow the GEP slots too.
#[test]
fn lease_table_free_except_n_invalid_store() {
    let source = "\
local a = {1}
local b = {2}
do
  local t = { {3}, {4} }
  a = t[0]
  b = t[1]
end
print(a[0], b[0])
";
    let ir = dump_llvm("tfe_n_ir", source);
    let ir_stderr = String::from_utf8_lossy(&ir.stderr);
    assert!(
        ir.status.success(),
        "precondition: --dump-llvm must still lower the 2-keep path: {ir_stderr}"
    );
    assert!(
        String::from_utf8_lossy(&ir.stdout).contains("@alm_tbl_free_except_n("),
        "precondition: the witness must still emit @alm_tbl_free_except_n"
    );

    let out = compile_and_run("tfe_n_run", source);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let lines = stdout_lines(&out);
    xfail("table-free-except-n-invalid-store", move || {
        assert!(
            out.status.success(),
            "the 2-keep TableFreeExcept must assemble and run cleanly: {stderr}"
        );
        assert!(
            !stderr.contains("alm leak error:"),
            "the fixed build leaked: {stderr}"
        );
        assert_eq!(lines, vec!["3\t4".to_string()]);
    });
}

/// One float-literal shape the backend cannot spell, and the output a
/// working build prints. `want` is `Some` only where the rendering is
/// not itself an open question: the values were measured in a scratch
/// build carrying a correct speller, and the runtime renders floats
/// with Rust's `Display`.
struct Unspellable {
    name: &'static str,
    literal: String,
    /// The exact expected line, or `None` where only "it assembles and
    /// prints one non-empty line" is this lease's business (the `max`
    /// shape's rendering is the float-formatting gap `AUDIT.md` §7
    /// already catalogues — not this lease's to pin).
    want: Option<&'static str>,
}

/// `src/backend/mod.rs` (`Instr::LoadFloat`): formats `f64` via Rust's
/// `{val:?}`, which is not LLVM IR constant syntax for every value the
/// lexer accepts (`[0-9]+\\.[0-9]+` parses to any finite or infinite
/// `f64`). The rule, measured against Clang: a double constant must
/// not look like an integer — `1.0e-7` and `1.7976931348623157e308`
/// assemble, `1e-7` and `1e308` do not (`error: integer/byte constant
/// must have integer/byte type`), and `inf` is not a value token
/// (`error: expected value token`). Three shapes fail to assemble.
fn unspellable_float_literals() -> Vec<Unspellable> {
    let nines = |n: usize| "9".repeat(n);
    vec![
        // Rust Debug prints `1e-7`: an integer-looking significand.
        Unspellable {
            name: "small",
            literal: "0.0000001".to_string(),
            want: Some("0.0000001"),
        },
        // A finite literal at the top of the range prints `1e308` — the
        // same integer-looking significand. The fixed build assembles
        // it and prints a 309-digit decimal; that rendering is not this
        // lease's to pin.
        Unspellable {
            name: "max",
            literal: format!("{}.0", nines(308)),
            want: None,
        },
        // An overflowing literal is `f64::INFINITY`, printed `inf`.
        Unspellable {
            name: "overflow",
            literal: format!("{}.0", nines(310)),
            want: Some("inf"),
        },
    ]
}

fn lease_float_literal_unspellable(lit: &Unspellable) {
    let source = format!("print({} + 0.0)\n", lit.literal);
    let ir = dump_llvm(&format!("float_{}_ir", lit.name), &source);
    let ir_stderr = String::from_utf8_lossy(&ir.stderr);
    assert!(
        ir.status.success(),
        "precondition: --dump-llvm must still reach the backend for shape {:?} — \
         retire this lease if the lexer now refuses the literal: {ir_stderr}",
        lit.name
    );

    let out = compile_and_run(&format!("float_{}_run", lit.name), &source);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let lines = stdout_lines(&out);
    let literal = lit.literal.clone();
    let want = lit.want.map(str::to_string);
    let name = lit.name;
    xfail(&format!("float-literal-unspellable-{name}"), move || {
        assert!(
            out.status.success(),
            "literal {literal} must assemble and run cleanly: {stderr}"
        );
        assert!(
            !stderr.contains("alm leak error:"),
            "the fixed build leaked: {stderr}"
        );
        match &want {
            Some(want) => assert_eq!(lines, vec![want.clone()], "the loaded value"),
            None => assert_eq!(lines.len(), 1, "one printed line for shape {name}"),
        }
    });
}

#[test]
fn lease_float_literal_small_unspellable() {
    lease_float_literal_unspellable(&unspellable_float_literals()[0]);
}

#[test]
fn lease_float_literal_max_unspellable() {
    lease_float_literal_unspellable(&unspellable_float_literals()[1]);
}

#[test]
fn lease_float_literal_overflow_unspellable() {
    lease_float_literal_unspellable(&unspellable_float_literals()[2]);
}
