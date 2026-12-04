//! The IR goldens: the 322 locked cases — lowered with the case's own
//! flags, rendered, and compared against `tests/goldens/ir/<name>.ir`.
//! `ALM_BLESS=1` writes the missing or moved files (the one-time
//! blessing is the only write); a red run names every differing file,
//! and a re-bless is never the answer (law 9).

mod common;

use alm::pipeline::Stage;
use common::{case_text_of, lock_names, lowered};
use std::path::PathBuf;

fn goldens_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/goldens/ir")
}

fn blessing() -> bool {
    !std::env::var("ALM_BLESS").unwrap_or_default().is_empty()
}

#[test]
fn every_locked_cases_dump_is_frozen() {
    let names = lock_names();
    common::assert_lock_store_census(&names);
    let bless = blessing();

    let mut born = 0usize;
    let mut missing: Vec<String> = Vec::new();
    let mut moved: Vec<String> = Vec::new();
    for name in &names {
        let text = case_text_of(name);
        let program = match lowered(name.clone(), text, true) {
            Ok(program) => program,
            Err((Stage::Panicked, msg)) => {
                panic!("{name}: the lowerer panicked ({msg}) — panics must be 0")
            }
            Err((stage, msg)) => panic!("{name}: a locked case refused at {stage:?}: {msg}"),
        };
        let dump = program.render();

        let path = goldens_dir().join(format!("{name}.ir"));
        if bless {
            std::fs::create_dir_all(goldens_dir()).expect("the goldens directory");
            std::fs::write(&path, &dump)
                .unwrap_or_else(|e| panic!("{} unwritable: {e}", path.display()));
            born += 1;
        } else {
            match std::fs::read_to_string(&path) {
                Ok(want) => {
                    if want != dump {
                        moved.push(name.clone());
                    }
                }
                Err(_) => missing.push(name.clone()),
            }
        }
    }
    if bless {
        println!("IR goldens born: {born}");
    } else {
        assert!(
            missing.is_empty() && moved.is_empty(),
            "the IR goldens moved — a red run names every file, and a \
             re-bless is never the answer (law 9):\n  missing: {missing:?}\n  \
             moved:  {moved:?}"
        );
    }
}
