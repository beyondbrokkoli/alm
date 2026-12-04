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
//! Two leases stand in the tree: `floor-div-neg1-sign` below and
//! `field-obj-arm-scan` in `tests/ownership_pins.rs`. The three
//! float-literal ones (`float-literal-unspellable-{small,max,overflow}`)
//! were retired when `backend::spell_double` landed: that law is a
//! corpus case now, `cases/float_literal_extremes.lua`, judged against
//! both Lua runtimes. The two `-0.0` ones (`float-move-drops-neg-zero`,
//! `float-neg-zero-fsub`) retired when the sign of zero became a law of
//! the surface (D6): their case is `cases/neg_zero_sign.lua`.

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
