//! The lock leg (8.1) — L8's acceptance test, and the first time a
//! mismatch can only be the emitter or the debug facts the lowerer
//! mints: every emitted `.ll` equals the oracle's, byte for byte. The
//! 311 clean locks against the frozen files; the nine len-family locks
//! against the oracle's fresh IR (their locks are the declined lane's
//! before-picture — `LIFETIME_PINS.md`, never compared). The orphan is
//! reported, never compared.
//!
//! One normalization, on both sides: the `!DIFile` directory
//! (`common::normalize_difile`). Nothing else moves — not a register, not
//! a declare, not a `!dbg` id.
//!
//! On a mismatch the receipt is the first differing line and its
//! neighbours, never the whole file; the IR dump line for that register
//! names the side (`LOG.md` → L7).

mod common;

use alm::pipeline::Stage;
use common::{
    LEN_FAMILY_LOCKS, ORPHAN_LOCK, case_text_of, cases_dir, compiled, locks_dir, normalize_difile,
    oracle_ir, read_lock_text,
};
use std::collections::BTreeSet;

/// The program's `source_file` for a lock's case: the case's real path,
/// the way the CLI resolves it.
fn case_path(name: &str) -> String {
    cases_dir()
        .join(format!("{name}.lua"))
        .display()
        .to_string()
}

/// The emitted `.ll` for a locked case — a refusal here is a port bug,
/// and a `Panicked` is counted and asserted zero.
fn emitted(name: &str) -> String {
    let text = case_text_of(name);
    match compiled(case_path(name), text, true) {
        Ok(ir) => normalize_difile(&ir),
        Err((Stage::Panicked, msg)) => {
            panic!("{name}: the backend panicked ({msg}) — panics must be 0")
        }
        Err((stage, msg)) => panic!("{name}: a locked case refused at {stage:?}: {msg}"),
    }
}

/// The failure's receipt: the first differing line with one neighbour
/// on each side, both texts, and the two line counts.
fn assert_byte_equal(name: &str, got: &str, want: &str) {
    if got == want {
        return;
    }
    let g: Vec<&str> = got.lines().collect();
    let w: Vec<&str> = want.lines().collect();
    let at = (0..g.len().min(w.len()))
        .find(|&i| g[i] != w[i])
        .unwrap_or_else(|| g.len().min(w.len()));
    let show = |side: &str, lines: &[&str]| {
        let from = at.saturating_sub(1);
        let to = (at + 2).min(lines.len());
        let rows: Vec<String> = (from..to)
            .map(|i| {
                let mark = if i == at { '>' } else { ' ' };
                format!("    {side}{mark} {:>4} {}", i + 1, lines[i])
            })
            .collect();
        rows.join("\n")
    };
    panic!(
        "{name}: the emission differs from the oracle at line {}\n{}\n{}",
        at + 1,
        show("alm : ", &g),
        show("lock: ", &w),
    );
}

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

fn clean_locks() -> Vec<String> {
    lock_names()
        .into_iter()
        .filter(|n| !LEN_FAMILY_LOCKS.contains(&n.as_str()) && n.as_str() != ORPHAN_LOCK)
        .collect()
}

#[test]
fn the_three_eleven_clean_locks_equal_the_emitted_ir_byte_for_byte() {
    let names = clean_locks();
    assert_eq!(names.len(), 311, "the trustworthy set moved");

    let mut equal = 0;
    for name in &names {
        assert_byte_equal(name, &emitted(name), &read_lock_text(name));
        equal += 1;
    }
    assert_eq!(equal, 311, "311 / 311");
}

#[test]
fn the_nine_len_family_locks_equal_the_oracles_fresh_ir() {
    assert_eq!(LEN_FAMILY_LOCKS.len(), 9);
    let mut equal = 0;
    for name in LEN_FAMILY_LOCKS {
        // One scratch run per case: the oracle's fresh IR is the
        // before-picture's opposite side, never the lock's. The name
        // carries the case's suffix, so the oracle compiles the real
        // file and its `!DIFile` names what alm's names.
        let fresh = oracle_ir(&format!("{name}.lua"), &case_text_of(name));
        assert_byte_equal(name, &emitted(name), &normalize_difile(&fresh));
        equal += 1;
    }
    assert_eq!(equal, 9, "9 / 9");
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

#[test]
fn the_lock_census_is_what_was_measured() {
    let names = lock_names();
    assert_eq!(names.len(), 321, "the lock directory's size moved");
    assert_eq!(clean_locks().len(), 311, "the trustworthy set moved");
    assert_eq!(LEN_FAMILY_LOCKS.len(), 9);
}
