//! The lock store: its directory and sorted names, the frozen
//! censuses, the set-inclusion law `assert_lock_store_census`, the
//! skeleton readers over stored locks, the census's input side
//! (`read_lock_text`), and the `!DIFile` normalization.

use super::skeleton::{Skeleton, ll_skeleton, ll_skeleton_mode};
use std::path::PathBuf;

/// The nine len-family locks. They are read only by the
/// stale-lock witness, with `lock_skeleton_lenient`, never by the
/// census.
pub const LEN_FAMILY_LOCKS: &[&str] = &[
    "any_adopt_store",
    "ctor_expr_key_len_border",
    "fill_bound_mutated_through_call",
    "index_base1_sparse_threshold",
    "index_base1_stalemin_entry_declines",
    "len_runtime_border",
    "len_sparse_ctor_border",
    "len_store_built_border",
    "len_store_value_border",
];

/// The lock store's frozen size: every `.ll` in `lock/`.
pub const LOCK_CENSUS: usize = 322;

/// The len-family slice of that store — the nine run-surface mints,
/// read only through `lock_skeleton_lenient`.
pub const LEN_FAMILY_CENSUS: usize = 9;

pub fn locks_dir() -> PathBuf {
    // alm's own lock store — local state by design, deliberately
    // gitignored: `lua reset.lua` mints it from the release build and
    // stamps the minting commit into `.origin`. A fresh clone carries
    // none; the initiation ritual on new ground is
    // `cargo build --release --workspace && lua reset.lua`.
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lock")
}

/// The lock store's names, sorted: every `.ll` under `locks_dir()`.
pub fn lock_names() -> Vec<String> {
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
    // Every lock's case lives in alm's corpus, so every lock rides
    // the golden walk.
    names
}

/// The lock census as one set-inclusion law, stated once: the store
/// holds `LOCK_CENSUS` locks, `LEN_FAMILY_LOCKS` holds
/// `LEN_FAMILY_CENSUS` of them, and the clean locks — every name
/// outside that family — are the remaining
/// `LOCK_CENSUS - LEN_FAMILY_CENSUS`. Asserts all three legs and
/// returns the clean locks' names, in `lock_names`' sorted order.
pub fn assert_lock_store_census(names: &[String]) -> Vec<String> {
    assert_eq!(names.len(), LOCK_CENSUS, "the lock directory's size moved");
    assert_eq!(
        LEN_FAMILY_LOCKS.len(),
        LEN_FAMILY_CENSUS,
        "the len-family census moved"
    );
    let clean: Vec<String> = names
        .iter()
        .filter(|n| !LEN_FAMILY_LOCKS.contains(&n.as_str()))
        .cloned()
        .collect();
    assert_eq!(
        clean.len(),
        LOCK_CENSUS - LEN_FAMILY_CENSUS,
        "the trustworthy set moved"
    );
    clean
}

pub fn lock_skeleton(name: &str) -> Skeleton {
    ll_skeleton(&read_lock(name))
}

pub fn lock_skeleton_lenient(name: &str) -> Skeleton {
    ll_skeleton_mode(&read_lock(name), true)
}

fn read_lock(name: &str) -> String {
    let path = locks_dir().join(format!("{name}.ll"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{} unreadable: {e}", path.display()))
}

/// A lock's text, verbatim (the census's input side).
pub fn read_lock_text(name: &str) -> String {
    read_lock(name)
}

/// The lock census's one normalization: every lock
/// carries `directory: "<CASES_DIR>"` in its `!DIFile` line; a fresh
/// emission names the real directory. Applied to both sides — a lock
/// passes through unchanged — the texts compare byte for byte.
pub fn normalize_difile(text: &str) -> String {
    const KEY: &str = "directory: \"";
    let start = text
        .find(KEY)
        .unwrap_or_else(|| panic!("no `!DIFile` line in the emission:\n{text}"));
    let value = start + KEY.len();
    let end = value
        + text[value..]
            .find('"')
            .expect("the DIFile directory's closing quote");
    format!("{}<CASES_DIR>{}", &text[..value], &text[end..])
}
