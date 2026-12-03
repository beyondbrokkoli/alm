//! The lock test — the first place a mismatch can only be the emitter
//! or the debug facts the lowerer mints: every emitted `.ll` equals
//! its lock byte for byte, the 313 clean locks and the nine
//! len-family locks alike, all against the frozen lock files.
//!
//! One normalization, on both sides: the `!DIFile` directory
//! (`common::normalize_difile`). Nothing else moves — not a register, not
//! a declare, not a `!dbg` id.
//!
//! On a mismatch the report is the first differing line and its
//! neighbours, never the whole file; the IR dump line for that register
//! names the side.

mod common;

use alm::pipeline::Stage;
use common::{
    LEN_FAMILY_LOCKS, case_text_of, cases_dir, compiled, locks_dir, normalize_difile,
    read_lock_text,
};

/// The program's `source_file` for a lock's case: the case's real path,
/// the way the CLI resolves it.
fn case_path(name: &str) -> String {
    cases_dir()
        .join(format!("{name}.lua"))
        .display()
        .to_string()
}

/// The emitted `.ll` for a locked case — a refusal here is a bug,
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

/// The failure's report: the first differing line with one neighbour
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

fn clean_locks() -> Vec<String> {
    lock_names()
        .into_iter()
        .filter(|n| !LEN_FAMILY_LOCKS.contains(&n.as_str()))
        .collect()
}

#[test]
fn the_clean_locks_equal_the_emitted_ir_byte_for_byte() {
    let names = clean_locks();
    // The trustworthy set: 322 locks minus the nine len-family locks,
    // len_reserve_default_surface's included — its case lives in alm's
    // corpus and its lock is verified like the rest.
    assert_eq!(names.len(), 313, "the trustworthy set moved");

    let mut equal = 0;
    for name in &names {
        assert_byte_equal(name, &emitted(name), &read_lock_text(name));
        equal += 1;
    }
    assert_eq!(equal, 313, "313 / 313");
}

#[test]
fn the_nine_len_family_locks_equal_the_emitted_ir_byte_for_byte() {
    assert_eq!(LEN_FAMILY_LOCKS.len(), 9);
    // The len locks: alm's own lock store holds the run-surface
    // mints, so the law is lock byte-identity against alm's emitted
    // IR. The run surface stays oracle-free:
    // `the_len_family_locks_are_not_the_oracles` (ir_skeleton) keeps
    // that boundary pinned.
    let mut equal = 0;
    for name in LEN_FAMILY_LOCKS {
        assert_byte_equal(name, &emitted(name), &read_lock_text(name));
        equal += 1;
    }
    assert_eq!(equal, 9, "9 / 9");
}

#[test]
fn the_lock_census_is_what_was_measured() {
    let names = lock_names();
    assert_eq!(names.len(), 322, "the lock directory's size moved");
    assert_eq!(clean_locks().len(), 313, "the trustworthy set moved");
    assert_eq!(LEN_FAMILY_LOCKS.len(), 9);
}
