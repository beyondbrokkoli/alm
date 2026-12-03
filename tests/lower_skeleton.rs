//! The skeleton test — the first place a mismatch can only be the
//! lowerer. Every lowered case's skeleton equals its lock: the 313
//! clean locks byte for byte, and the nine len-family locks the same
//! way against alm's own lock store.

mod common;

use common::{
    LEN_FAMILY_LOCKS, cases_dir, ir_skeleton, lock_skeleton, locks_dir, lowered, standalone_of,
};

/// The four `--exe` locks.
const EXE_LOCKS: &[&str] = &[
    "ffi_mint_reserve_roundtrip",
    "ffi_mint_escape_by_move",
    "ffi_sizeof_roundtrip",
    "ffi_second_writer_skip",
];

/// The three module-root cases (`--module-root=cases/modules`).
const MODULE_ROOT_LOCKS: &[&str] = &[
    "require_cache_binds_twice",
    "require_chain",
    "require_two_modules",
];

fn lock_names() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(locks_dir())
        .expect(
            "the lock store lock/ is absent — locks are local by design, \
             never committed: mint them with `cargo build --release \
             --workspace` + `lua reset.lua`, then regrow the goldens with \
             `ALM_BLESS=1 cargo test`",
        )
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x.to_string_lossy() == "ll"))
        .map(|p| {
            p.file_stem()
                .expect("a lock file has a stem")
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    names
}

fn case_text(name: &str) -> String {
    let path = cases_dir().join(format!("{name}.lua"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{} unreadable: {e}", path.display()))
}

/// The failure's report: the case, the first differing line, the two
/// datums — never the whole skeleton. Three explicit cases: a first
/// differing line, a line-count difference, and — lines equal — the
/// counters and the symbols diff. The counters are minted inside the
/// same `call`/`br`/`ret`/`phi` emitters that push the lines, so the
/// third class is near-impossible; it is insurance, not a fix.
fn assert_skeleton_equal(name: &str, got: &common::Skeleton, want: &common::Skeleton) {
    if got == want {
        return;
    }
    let datums = format!(
        "datums: alm strreg {:?} arg_kind {:?} — \
         lock strreg {:?} arg_kind {:?}",
        got.strreg, got.arg_kind, want.strreg, want.arg_kind
    );
    for (i, (a, b)) in got.lines.iter().zip(want.lines.iter()).enumerate() {
        if a != b {
            panic!("{name}: first differing line {i}:\n  alm : {a}\n  lock: {b}\n  {datums}");
        }
    }
    if got.lines.len() != want.lines.len() {
        panic!(
            "{name}: line counts differ: alm {}, lock {}\n  {datums}",
            got.lines.len(),
            want.lines.len()
        );
    }
    panic!(
        "{name}: the lines are equal but the counters drift —\n  \
         alm : (calls {}, brs {}, rets {}, phis {})\n  \
         lock: (calls {}, brs {}, rets {}, phis {})\n  \
         symbols alm: {:?}\n  symbols lock: {:?}\n  {datums}",
        got.calls,
        got.brs,
        got.rets,
        got.phis,
        want.calls,
        want.brs,
        want.rets,
        want.phis,
        got.symbols,
        want.symbols,
    );
}

/// A locked case must lower: a refusal here is a bug, and a
/// `Panicked` is counted and asserted zero.
fn lower_locked(name: &str) -> alm::ir::IrProgram {
    let text = case_text(name);
    match lowered(name.to_string(), text, true) {
        Ok(program) => program,
        Err((alm::pipeline::Stage::Panicked, msg)) => {
            panic!("{name}: the lowerer panicked ({msg}) — panics must be 0")
        }
        Err((stage, msg)) => panic!("{name}: a locked case refused at {stage:?}: {msg}"),
    }
}

#[test]
fn the_clean_locks_equal_their_lowered_skeletons() {
    let names: Vec<String> = lock_names()
        .into_iter()
        .filter(|n| !LEN_FAMILY_LOCKS.contains(&n.as_str()))
        .collect();
    // The trustworthy set: 322 locks minus the nine len-family locks,
    // len_reserve_default_surface's included — its case lives in alm's
    // corpus and its lock is verified like the rest.
    assert_eq!(names.len(), 313, "the trustworthy set moved");

    let mut equal = 0;
    for name in &names {
        let program = lower_locked(name);
        let got = ir_skeleton(&program);
        let want = lock_skeleton(name);
        assert_skeleton_equal(name, &got, &want);
        equal += 1;
    }
    assert_eq!(equal, 313, "313 / 313");
}

#[test]
fn the_nine_len_family_locks_equal_their_lowered_skeletons() {
    assert_eq!(LEN_FAMILY_LOCKS.len(), 9);
    // The len locks: alm's own lock store holds the run-surface
    // mints, so the law is skeleton identity against alm's lowered
    // IR. The run surface stays oracle-free:
    // `the_len_family_locks_are_not_the_oracles` (ir_skeleton) keeps
    // that boundary pinned.
    let mut equal = 0;
    for name in LEN_FAMILY_LOCKS {
        let program = lower_locked(name);
        let got = ir_skeleton(&program);
        let want = lock_skeleton(name);
        assert_skeleton_equal(name, &got, &want);
        equal += 1;
    }
    assert_eq!(equal, 9, "9 / 9");
}

#[test]
fn exe_locks_lower_standalone() {
    for name in EXE_LOCKS {
        let text = case_text(name);
        assert!(
            standalone_of(&text),
            "{name}: an --exe case's FLAGS must arm standalone"
        );
        let program = lower_locked(name);
        // The `args` half, pinned thin: `references_arg` reads the
        // identifier `arg`, and none of the four --exe cases carries
        // it — every corpus exe is `args: false`. The `true` branch
        // has no corpus witness and the corpus is frozen, so it is
        // documented here rather than pinned. The goldens freeze
        // `takes-arg` for these four dumps anyway.
        assert!(
            matches!(program.entry, alm::ir::EntryKind::Exe { args: false }),
            "{name}: --exe arms EntryKind::Exe {{ args: false }}, got {:?}",
            program.entry
        );
        let got = ir_skeleton(&program);
        let want = lock_skeleton(name);
        assert_skeleton_equal(name, &got, &want);
    }
}

#[test]
fn module_root_cases_lower_the_splice() {
    for name in MODULE_ROOT_LOCKS {
        let program = lower_locked(name);
        let got = ir_skeleton(&program);
        let want = lock_skeleton(name);
        assert_skeleton_equal(name, &got, &want);
    }
}
