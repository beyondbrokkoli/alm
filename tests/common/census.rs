//! The census snapshot (D8, rule 12): what the battery measures over
//! the corpus, frozen as text under `tests/census/<kind>.txt`. A
//! census is never hand-typed: the snapshot's diff is the receipt, and
//! only its own switch rewrites it — the golden bless and the
//! fresh-clone flow cannot touch a snapshot.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, OnceLock};

/// The snapshot directory: `tests/census/` beside the tests, or the
/// `ALM_CENSUS_DIR` override (the unit test's temp dir).
fn census_dir() -> PathBuf {
    if let Some(dir) = std::env::var_os("ALM_CENSUS_DIR") {
        return PathBuf::from(dir);
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/census")
}

/// The switch is its own: a census bless reads `ALM_CENSUS_BLESS`,
/// never `ALM_BLESS`.
fn bless_switch() -> bool {
    std::env::var("ALM_CENSUS_BLESS").is_ok_and(|v| !v.is_empty())
}

/// One process-wide gate: the override and the switch are process
/// globals, so a check and the unit test's env window must not
/// interleave.
fn gate() -> &'static Mutex<()> {
    static GATE: OnceLock<Mutex<()>> = OnceLock::new();
    GATE.get_or_init(|| Mutex::new(()))
}

fn locked() -> MutexGuard<'static, ()> {
    gate().lock().unwrap_or_else(|e| e.into_inner())
}

/// The census gate, exposed for one reader class outside the census:
/// the golden tests' switch reads (`ALM_BLESS` / `ALM_BLESS_NEW`). A
/// census unit test's env window sets and removes process-global
/// variables while it runs, and a switch read that lands inside the
/// window reads the window's value, not the run's — since I-38b this
/// was rationalized as harmless ("the window only ever widens"), and
/// I-39 breaks that: a spurious `ALM_BLESS=1` turns the mint-new bless
/// into a full bless, which rewrites a drifted held golden instead of
/// staying red. The gate is free exactly when the environment is the
/// run's own, so a gate-held read cannot race a window.
pub fn env_lock() -> MutexGuard<'static, ()> {
    locked()
}

/// Straight to the real stderr: the test harness captures `println!`,
/// and the receipt must land in the console on a passing bless too.
fn emit(text: &str) {
    let mut err = std::io::stderr().lock();
    let _ = err.write_all(text.as_bytes());
    let _ = err.write_all(b"\n");
}

/// A census snapshot: what the battery measures over the corpus, frozen
/// as text under `tests/census/<kind>.txt`. The switch is its own:
/// `ALM_CENSUS_BLESS=1` births a missing snapshot, accepts a moved one
/// and prints the receipt; `ALM_BLESS` (the goldens' switch) is never
/// read here. Not blessing, a missing snapshot or a moved line panics,
/// naming the first differing line as want/got. `measured` lands with
/// exactly one trailing newline; its ordering is the caller's.
pub fn check(kind: &str, measured: &str) {
    let _guard = locked();
    match check_in(&census_dir(), kind, measured, bless_switch()) {
        Ok(()) => {}
        Err(message) => panic!("{message}"),
    }
}

/// The core, parameterized for the unit test: directory, switch and
/// measured text explicit. The `Err` carries the full panic text.
fn check_in(dir: &Path, kind: &str, measured: &str, bless: bool) -> Result<(), String> {
    let path = dir.join(format!("{kind}.txt"));
    let want = normalize(measured);
    let Some(old) = std::fs::read_to_string(&path).ok().map(|t| normalize(&t)) else {
        if !bless {
            return Err(format!(
                "census '{kind}': no snapshot — ALM_CENSUS_BLESS=1 births it ({})",
                path.display()
            ));
        }
        let lines = write_snapshot(dir, &path, &want)
            .map_err(|e| format!("census '{kind}': the birth failed: {e}"))?;
        emit(&format!("census {kind}: {lines} lines moved"));
        for line in want.lines() {
            emit(&format!("+ {line}"));
        }
        return Ok(());
    };
    if old == want {
        return Ok(());
    }
    let diff = line_diff(&old, &want);
    let moved: usize = diff.iter().map(Diff::moved).sum();
    let receipt = receipt_lines(&diff);
    if bless {
        write_snapshot(dir, &path, &want)
            .map_err(|e| format!("census '{kind}': the rewrite failed: {e}"))?;
        emit(&format!("census {kind}: {moved} lines moved"));
        for line in &receipt {
            emit(line);
        }
        return Ok(());
    }
    let (line, want_line, got_line) = first_difference(&diff);
    Err(format!(
        "census '{kind}' moved: {moved} line(s) — ALM_CENSUS_BLESS=1 accepts it; \
         tests/census/{kind}.txt's diff is the receipt\n  first difference at line {line} \
         — want '{want_line}', got '{got_line}'\n{}",
        receipt.join("\n")
    ))
}

/// One trailing newline, whatever the caller's text ended with.
fn normalize(text: &str) -> String {
    let mut out = text.trim_end_matches('\n').to_string();
    out.push('\n');
    out
}

fn write_snapshot(dir: &Path, path: &Path, want: &str) -> std::io::Result<usize> {
    std::fs::create_dir_all(dir)?;
    std::fs::write(path, want)?;
    Ok(want.lines().count())
}

/// One aligned line of the snapshot diff.
enum Diff {
    Same,
    Del(String),
    Add(String),
}

impl Diff {
    /// The receipt lines a diff line contributes: a moved line is a
    /// removal or an addition.
    fn moved(&self) -> usize {
        match self {
            Diff::Same => 0,
            Diff::Del(_) | Diff::Add(_) => 1,
        }
    }
}

/// The receipt: every moved pair in walk order, `− old` / `+ new`.
fn receipt_lines(diff: &[Diff]) -> Vec<String> {
    diff.iter()
        .filter_map(|d| match d {
            Diff::Same => None,
            Diff::Del(line) => Some(format!("− {line}")),
            Diff::Add(line) => Some(format!("+ {line}")),
        })
        .collect()
}

/// The line diff, LCS-aligned — a snapshot's edit is a handful of
/// lines, so the quadratic table is cheap at these sizes.
fn line_diff(old: &str, new: &str) -> Vec<Diff> {
    let a: Vec<&str> = old.lines().collect();
    let b: Vec<&str> = new.lines().collect();
    let (n, m) = (a.len(), b.len());
    let width = m + 1;
    let mut lcs = vec![0usize; (n + 1) * width];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            lcs[i * width + j] = if a[i] == b[j] {
                lcs[(i + 1) * width + j + 1] + 1
            } else {
                lcs[(i + 1) * width + j].max(lcs[i * width + j + 1])
            };
        }
    }
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < n && j < m {
        if a[i] == b[j] {
            out.push(Diff::Same);
            i += 1;
            j += 1;
        } else if lcs[(i + 1) * width + j] >= lcs[i * width + j + 1] {
            out.push(Diff::Del(a[i].to_string()));
            i += 1;
        } else {
            out.push(Diff::Add(b[j].to_string()));
            j += 1;
        }
    }
    out.extend(a[i..].iter().map(|l| Diff::Del((*l).to_string())));
    out.extend(b[j..].iter().map(|l| Diff::Add((*l).to_string())));
    out
}

/// The first differing line, named as want/got: the snapshot's line
/// number (one-based) and the first hunk's first old/new line.
fn first_difference(diff: &[Diff]) -> (usize, String, String) {
    let mut old_line = 0usize;
    let mut i = 0usize;
    while i < diff.len() {
        if matches!(diff[i], Diff::Same) {
            old_line += 1;
            i += 1;
            continue;
        }
        let start = old_line + 1;
        let (mut want, mut got) = (None, None);
        while i < diff.len() && !matches!(diff[i], Diff::Same) {
            match &diff[i] {
                Diff::Same => unreachable!("exited on Same above"),
                Diff::Del(line) => {
                    if want.is_none() {
                        want = Some(line.clone());
                    }
                }
                Diff::Add(line) => {
                    if got.is_none() {
                        got = Some(line.clone());
                    }
                }
            }
            i += 1;
        }
        return (
            start,
            want.unwrap_or_else(|| "<none>".to_string()),
            got.unwrap_or_else(|| "<none>".to_string()),
        );
    }
    (old_line + 1, "<none>".to_string(), "<none>".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Restores the process environment the census reads, whatever the
    /// test's outcome. `ALM_BLESS` is only ever *set* inside the window
    /// — removing a value the golden binaries read concurrently could
    /// flip a real bless off — so the captured value comes back and no
    /// unset window opens for it.
    struct Env(Vec<(&'static str, Option<String>)>);

    impl Env {
        fn capture(names: &[&'static str]) -> Self {
            Env(names.iter().map(|n| (*n, std::env::var(n).ok())).collect())
        }
    }

    impl Drop for Env {
        fn drop(&mut self) {
            for (name, value) in &self.0 {
                // SAFETY: the census gate is held for the whole window,
                // so no concurrent census reader in this process
                // observes a transition; this puts the captured value
                // back.
                unsafe {
                    match value {
                        Some(v) => std::env::set_var(name, v),
                        None => std::env::remove_var(name),
                    }
                }
            }
        }
    }

    /// The snapshot laws, on a temp dir through the `ALM_CENSUS_DIR`
    /// override: births, passes on identical, red on a moved line
    /// naming it, red on missing — and `ALM_BLESS=1` alone writes
    /// nothing, because the switch is its own.
    #[test]
    fn census_snapshot_laws() {
        let _guard = locked();
        let _env = Env::capture(&["ALM_CENSUS_DIR", "ALM_CENSUS_BLESS", "ALM_BLESS"]);
        let tmp = std::env::temp_dir().join(format!("alm_census_laws_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).expect("temp census dir");
        // SAFETY: the census gate is held; the golden binaries' switch
        // reads (`ALM_BLESS` / `ALM_BLESS_NEW`) take it too
        // (`common::env_lock`), so no concurrent reader observes the
        // window — the environment a gate-holder sees is the run's own.
        unsafe {
            std::env::set_var("ALM_CENSUS_DIR", &tmp);
            std::env::remove_var("ALM_CENSUS_BLESS");
            std::env::set_var("ALM_BLESS", "1");
        }

        // Red on missing — and `ALM_BLESS=1` alone writes nothing.
        let err = check_in(&tmp, "t", "a\nb\n", bless_switch()).unwrap_err();
        assert!(
            err.starts_with("census 't': no snapshot — ALM_CENSUS_BLESS=1 births it"),
            "{err}"
        );
        assert!(!tmp.join("t.txt").exists(), "ALM_BLESS=1 birthed a census");

        // Births under its own switch, one trailing newline.
        unsafe { std::env::set_var("ALM_CENSUS_BLESS", "1") }
        check_in(&tmp, "t", "a\nb\n", bless_switch()).unwrap();
        assert_eq!(
            std::fs::read_to_string(tmp.join("t.txt")).unwrap(),
            "a\nb\n"
        );

        // Passes on identical — `ALM_BLESS=1` still set, still ignored.
        unsafe { std::env::remove_var("ALM_CENSUS_BLESS") }
        check_in(&tmp, "t", "a\nb\n", bless_switch()).unwrap();

        // Red on a moved line, naming it as want/got.
        let err = check_in(&tmp, "t", "a\nB\n", bless_switch()).unwrap_err();
        assert!(
            err.starts_with(
                "census 't' moved: 2 line(s) — ALM_CENSUS_BLESS=1 accepts it; \
                 tests/census/t.txt's diff is the receipt"
            ),
            "{err}"
        );
        assert!(err.contains("want 'b'"), "{err}");
        assert!(err.contains("got 'B'"), "{err}");

        // Red on a line the snapshot lacks.
        let err = check_in(&tmp, "t", "a\nb\nc\n", bless_switch()).unwrap_err();
        assert!(err.contains("got 'c'"), "{err}");

        // Blessing accepts a moved snapshot and rewrites it.
        unsafe { std::env::set_var("ALM_CENSUS_BLESS", "1") }
        check_in(&tmp, "t", "a\nB\n", bless_switch()).unwrap();
        assert_eq!(
            std::fs::read_to_string(tmp.join("t.txt")).unwrap(),
            "a\nB\n"
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
