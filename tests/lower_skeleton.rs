//! The skeleton leg (7.2) — the checkpoint's acceptance test, and the
//! first time a mismatch can only be the port. Every lowered case's
//! skeleton equals its lock: the 311 clean locks byte for byte, the
//! nine len-family locks against the oracle's fresh IR (their locks
//! are the declined lane's before-picture — `L7_HARNESS.md` §3, never
//! compared). The orphan is reported, never compared.

mod common;

use common::{
    LEN_FAMILY_LOCKS, ORPHAN_LOCK, cases_dir, ir_skeleton, ll_skeleton, lock_skeleton, locks_dir,
    lowered, oracle_ir, standalone_of,
};
use std::collections::BTreeSet;

/// The four `--exe` locks (`L7_HARNESS.md` §3: 4 `--exe`).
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
        .expect("the lock directory is readable")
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

/// The failure's receipt: the case, the first differing line, the two
/// datums — never the whole skeleton. Three explicit cases: a first
/// differing line, a line-count difference, and — lines equal — the
/// counters and the symbols diff. The counters are minted inside the
/// same `call`/`br`/`ret`/`phi` emitters that push the lines, so the
/// third class is near-impossible; it is insurance, not a fix (the
/// outside review's gap 1, adjudicated in `LAYER_NOTES.md` → L7).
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

/// A locked case must lower: a refusal here is a port bug, and a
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
fn the_three_eleven_clean_locks_equal_their_lowered_skeletons() {
    let names: Vec<String> = lock_names()
        .into_iter()
        .filter(|n| !LEN_FAMILY_LOCKS.contains(&n.as_str()) && n.as_str() != ORPHAN_LOCK)
        .collect();
    assert_eq!(names.len(), 311, "the trustworthy set moved");

    let mut equal = 0;
    for name in &names {
        let program = lower_locked(name);
        let got = ir_skeleton(&program);
        let want = lock_skeleton(name);
        assert_skeleton_equal(name, &got, &want);
        equal += 1;
    }
    assert_eq!(equal, 311, "311 / 311");
}

#[test]
fn the_nine_len_family_locks_equal_the_oracles_fresh_ir() {
    assert_eq!(LEN_FAMILY_LOCKS.len(), 9);
    let mut equal = 0;
    for name in LEN_FAMILY_LOCKS {
        let program = lower_locked(name);
        let got = ir_skeleton(&program);
        // One scratch run per case: the oracle's fresh IR is the
        // before-picture's opposite side, never the lock's.
        let fresh = oracle_ir(name, &case_text(name));
        let want = ll_skeleton(&fresh);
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
        // The `args` half, pinned thin (the outside review's gap 2,
        // adjudicated): `references_arg` reads the identifier `arg`, and
        // none of the four --exe cases carries it — every corpus exe is
        // `args: false`. The `true` branch has no corpus witness and the
        // corpus is frozen: receipt, never pin. From 7.3 the goldens
        // freeze `takes-arg` for these four dumps anyway.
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

#[test]
fn the_orphan_is_reported_never_compared() {
    let path = cases_dir().join(format!("{ORPHAN_LOCK}.lua"));
    assert!(
        !path.exists(),
        "{}: the orphan's case appeared — the census moved; \
         stop and re-measure it before trusting this leg",
        path.display()
    );
    let names: BTreeSet<String> = lock_names().into_iter().collect();
    assert!(
        names.contains(ORPHAN_LOCK),
        "{ORPHAN_LOCK}: the orphan lock vanished from lock/ — the census moved"
    );
    println!(
        "orphan lock {ORPHAN_LOCK}: no corpus case (renamed or retired) — \
         reported, never compared"
    );
}
