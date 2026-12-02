//! The mutation sweep (L3's port of mirror's
//! `corpus_mutations_never_desync_the_walks`): deterministic line
//! mutations of every corpus case that compiles; a mutant may be
//! accepted or refused at any stage, but the compiler never crashes.
//! (The L7 receipt spent at 7.3: a checker-accepted mutant must also
//! survive the lowerer — never `Panicked`, never dead at `Lower`; the
//! 8.1 arm: it emits too — never `Panicked`, and dead at `Backend`
//! only through one of mirror's three print refusals.)
//!
//! The 2,925-mutant floor is the pre-registered census (`L7_HARNESS.md`
//! §1); the runtime-owned classification is unchanged.

mod common;

use alm::diag::Diagnostic;
use common::{Rng, analyze_with_lever, cases_dir, collect_lua_files, fnv1a, lowered};

/// The emitter's whole refusal vocabulary, minted and rendered the way
/// the compiler mints and renders it (mirror `backend.rs:796–806`). The
/// checker refuses each shape first, so a mutant reaching one of these
/// at `Backend` is the oracle's own verdict, never a spurious death.
fn backend_refusals() -> [String; 3] {
    [
        Diagnostic::ty("tables cannot be printed").render(),
        Diagnostic::ty("the module surfaces cannot be printed").render(),
        Diagnostic::ty("closures cannot be printed").render(),
    ]
}

fn render(diags: &[Diagnostic]) -> String {
    diags
        .iter()
        .map(|d| d.render())
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn corpus_mutations_never_desync_the_walks() {
    const PER_OP: usize = 3;
    let mut checked = 0usize;
    let mut walk_accepted = 0usize;

    let mut files = Vec::new();
    collect_lua_files(&cases_dir(), &mut files);
    files.sort();

    for path in &files {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default()
            .to_string();
        let original = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("{} unreadable: {e}", path.display()));
        if !analyze_with_lever(name.clone(), original.clone(), true).is_ok() {
            continue;
        }
        let lines: Vec<&str> = original.lines().collect();
        let eligible: Vec<usize> = lines
            .iter()
            .enumerate()
            .filter(|(_, l)| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with("--")
            })
            .map(|(i, _)| i)
            .collect();
        if eligible.is_empty() {
            continue;
        }
        let mut rng = Rng::new(fnv1a(name.as_bytes()));
        for op in 0..3 {
            for _ in 0..PER_OP {
                let i = eligible[rng.below(eligible.len())];
                let mutant: Vec<&str> = match op {
                    0 => {
                        let mut m = lines.clone();
                        m.remove(i.min(m.len() - 1));
                        m
                    }
                    1 => {
                        let mut m = lines.clone();
                        let at = i.min(m.len());
                        m.insert(at, lines[i]);
                        m
                    }
                    _ => {
                        let mut m = lines.clone();
                        if i + 1 < m.len() {
                            m.swap(i, i + 1);
                        }
                        m
                    }
                };
                let mutant = mutant.join("\n");
                match analyze_with_lever(name.clone(), mutant.clone(), true) {
                    Ok(_) => {
                        walk_accepted += 1;
                        // The 7.3 arm: an accepted mutant lowers. A
                        // panic is the old failure; a lowerer refusal
                        // is a spurious diagnostic the skeleton could
                        // not see — a port bug either way.
                        match lowered(name.clone(), mutant.clone(), true) {
                            Ok(program) => {
                                // The 8.1 arm: an accepted mutant emits.
                                // The emitter's only refusals are
                                // mirror's three print refusals; one of
                                // those at `Backend` is the oracle's own
                                // verdict, anything else is a port bug. A
                                // panic escapes and fails the run.
                                if let Err((stage, diags)) = alm::pipeline::backend_stage(&program)
                                {
                                    let msg = render(&diags);
                                    assert_eq!(stage.name(), "backend", "mutant of {name}: {msg}");
                                    assert!(
                                        backend_refusals().contains(&msg),
                                        "a backend refusal that is not mirror's — mutant of {name}:\n{msg}\n{}",
                                        indent(&mutant),
                                    );
                                }
                            }
                            Err((alm::pipeline::Stage::Panicked, msg)) => panic!(
                                "the lowerer crashed — mutant of {name}\n\
                                 mutation: op {op} at line {}\ndiagnostics: \
                                 {msg}\nmutant:\n{}",
                                i + 1,
                                indent(&mutant),
                            ),
                            Err((stage, msg)) => panic!(
                                "a checker-accepted mutant died at \
                                 {stage:?} — a spurious lowerer diagnostic: \
                                 {msg}\nmutant:\n{}",
                                indent(&mutant),
                            ),
                        }
                    }
                    Err((stage, diags)) => {
                        if matches!(stage, alm::pipeline::Stage::Panicked) {
                            panic!(
                                "the compiler crashed — mutant of {name}\n\
                                 mutation: op {op} at line {}\ndiagnostics: \
                                 {diags}\nmutant:\n{}",
                                i + 1,
                                indent(&mutant),
                            );
                        }
                    }
                }
                checked += 1;
            }
        }
    }
    assert!(
        checked >= 2_925,
        "the mutation census moved below the pre-registered floor — \
         {checked} mutants over the frozen corpus (expected ≥ 2,925)"
    );
    assert!(
        walk_accepted >= 1,
        "0/{checked} corpus mutants survived the walk — the accepted \
         leg was never actually exercised"
    );
    eprintln!("corpus mutation coverage: checked={checked} walk_accepted={walk_accepted}");
}

fn indent(text: &str) -> String {
    text.lines()
        .map(|l| format!("  {l}"))
        .collect::<Vec<_>>()
        .join("\n")
}
