//! The IR goldens: the 322 locked cases, the same enumeration
//! `lower_skeleton.rs` uses — lowered with the case's own flags,
//! rendered, and compared against `tests/goldens/ir/<name>.ir`.
//! `ALM_BLESS=1` writes the missing or moved files (the one-time
//! blessing is the only write); a red run names every differing file,
//! and a re-bless is never the answer (law 9).
//!
//! The renderer↔skeleton cross-check rides the same loop: render each
//! program, project it with `ir_skeleton`, and compare the counts the
//! dump yields under the four laws — family-aware, never line-1:1. It
//! needs no oracle and no lock, and runs every time the goldens do.
//!
//! The four laws:
//! 1. the entry prologue is a backend fact, never a dump row —
//!    `sk.brs` is the dump's `br`/`jump` rows + 1 + one per
//!    `table-set-fast` row (its `cont bN` clause is the terminator,
//!    not a row); `ret` and `phi` rows are 1:1, `ret null` included;
//! 2. calls follow the layout; rows do not — a fast store prints its
//!    row at every layout and contributes 0 calls dense, 1 sparse; a
//!    `table-free … keep …` is one call, however long the keeps list;
//! 3. the conditional- and zero-call families — literal loads, `move`,
//!    `add`/`sub`/`mul`, `div`, `neg`, `sitofp`, `not`, `bind-args`,
//!    `phi`, non-`Any` comparisons, and `int-div`/`mod` on the `Float`
//!    face or with a non-zero `#k` print a row and zero calls;
//!    `int-div`/`mod` on the `Int` face with no `#k` or with `#0`
//!    mints `alm_div_zero_guard`; an `Any`-face comparison mints
//!    `alm_any_eq`; `print` with k operands is 2k calls, one row;
//!    every other family is one row, one call;
//! 4. the key's kind rides its defining row — the registers whose
//!    defining line is `str-key`/`str-key-const` resolve the `_skey`
//!    spellings; a two-pass read, nothing more.
//!
//! `dbg` rows, `block bN` headers and the `program:` header count in
//! no column.

mod common;

use alm::pipeline::Stage;
use common::{Skeleton, cases_dir, ir_skeleton, locks_dir, lowered};
use std::collections::BTreeMap;
use std::path::PathBuf;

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
    // Every lock's case lives in alm's corpus, so every lock rides
    // the golden walk.
    names
}

fn case_text(name: &str) -> String {
    let path = cases_dir().join(format!("{name}.lua"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{} unreadable: {e}", path.display()))
}

fn goldens_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/goldens/ir")
}

fn blessing() -> bool {
    !std::env::var("ALM_BLESS").unwrap_or_default().is_empty()
}

#[test]
fn every_locked_cases_dump_is_frozen_and_cross_checked() {
    let names = lock_names();
    assert_eq!(names.len(), 322, "the locked corpus moved");
    let bless = blessing();

    let mut born = 0usize;
    let mut missing: Vec<String> = Vec::new();
    let mut moved: Vec<String> = Vec::new();
    for name in &names {
        let text = case_text(name);
        let program = match lowered(name.clone(), text, true) {
            Ok(program) => program,
            Err((Stage::Panicked, msg)) => {
                panic!("{name}: the lowerer panicked ({msg}) — panics must be 0")
            }
            Err((stage, msg)) => panic!("{name}: a locked case refused at {stage:?}: {msg}"),
        };
        let dump = program.render();

        // The cross-check: the renderer and the skeleton projection
        // read the same `IrProgram`. The locks are the fixed point —
        // ll_locks and lower_skeleton green pin the projection, so a
        // disagreement indicts the renderer by default.
        let sk = ir_skeleton(&program);
        cross_check(name, &dump, &sk);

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
        println!("IR goldens born: {born} (skeleton leg green at the birth)");
    } else {
        assert!(
            missing.is_empty() && moved.is_empty(),
            "the IR goldens moved — a red run names every file, and a \
             re-bless is never the answer (law 9):\n  missing: {missing:?}\n  \
             moved:  {moved:?}"
        );
    }
}

/// The counts the dump yields under the four laws.
#[derive(Default, PartialEq)]
struct Counts {
    calls: usize,
    brs: usize,
    rets: usize,
    phis: usize,
    fast_rows: usize,
    symbols: BTreeMap<String, usize>,
}

impl Counts {
    fn call(&mut self, sym: &str) {
        self.calls += 1;
        *self.symbols.entry(sym.to_string()).or_default() += 1;
    }
}

fn cross_check(name: &str, dump: &str, sk: &Skeleton) {
    let mut got = Counts::default();

    // Pass one: the str-key-defined registers (law 4). The dump's
    // register spellings are the IR's own — `%vN`, one definition
    // each (the projection asserts SSA; the renderer rides it).
    let mut skeys: BTreeMap<String, ()> = BTreeMap::new();
    for raw in dump.lines() {
        let line = raw.trim_start();
        let Some((reg, rest)) = line.split_once(" = ") else {
            continue;
        };
        if !reg.starts_with("%v") {
            continue;
        }
        let family = rest.split(' ').next().unwrap_or("");
        if family == "str-key" || family == "str-key-const" {
            skeys.insert(reg.to_string(), ());
        }
    }

    // Pass two: the families.
    for raw in dump.lines() {
        let line = raw.trim_start();
        if line.is_empty()
            || line.starts_with("program:")
            || line.starts_with("block b")
            || line.starts_with("dbg ")
        {
            continue;
        }
        if line.starts_with("jump b") {
            got.brs += 1;
            continue;
        }
        if line.starts_with("br ") {
            got.brs += 1;
            continue;
        }
        if line.starts_with("ret ") {
            got.rets += 1;
            continue;
        }
        let (target, rest) = match line.split_once(" = ") {
            Some((reg, rest)) if reg.starts_with("%v") => (Some(reg), rest),
            _ => (None, line),
        };
        let (family, tail) = rest.split_once(' ').unwrap_or((rest, ""));
        match family {
            // Zero-call rows (law 3). The phi is one of them — and a
            // row the ret/phi 1:1 law counts.
            "bind-args" | "load-int" | "load-float" | "load-bool" | "load-null"
            | "load-any-zero" | "load-string" | "str-key-const" | "move" | "add" | "sub"
            | "mul" | "sitofp" | "div" | "neg" | "not" => {}
            "phi" => {
                got.phis += 1;
            }
            // One row, one call.
            "str-key" => got.call("alm_str_key"),
            "str-len" => got.call("alm_str_len"),
            "str-concat" => got.call("alm_str_concat"),
            "str-tonumber" => got.call("alm_str_tonumber"),
            "any-len" => got.call("alm_any_len"),
            "tbl-len" => got.call("alm_tbl_len"),
            "table-new" => got.call("alm_tbl_new"),
            // [len-run] The ctor's positional stamp faces the runtime's
            // one additive symbol — the goldens' own law reads it.
            "table-border-set" => got.call("alm_tbl_border_set"),
            "table-reserve" => got.call("alm_tbl_reserve"),
            "table-reserve-widened" => got.call("alm_tbl_reserve_widened"),
            "sys-alloc-count" => got.call("sys_alloc_count"),
            "sys-exec-count" => got.call("sys_exec_count"),
            "coro-create" => got.call("alm_coro_create"),
            "coro-resume" => got.call("alm_coro_resume"),
            "coro-yield" => got.call("alm_coro_yield"),
            "coro-status" => got.call("alm_coro_status"),
            "coro-close" => got.call("alm_coro_close"),
            "ffi-load" => got.call("alm_ffi_load"),
            "ffi-arg-kind" => got.call("alm_ffi_arg_kind"),
            "ffi-call" => got.call("alm_ffi_call"),
            "assert-guard" => got.call("alm_assert_guard"),
            "error-raise" => got.call("alm_error_raise"),
            // The pack's elem clause names the runtime face.
            "any-pack" => {
                let elem = elem_clause(tail);
                got.call(match elem {
                    "Int" => "alm_any_from_int",
                    "Float" => "alm_any_from_float",
                    "Bool" => "alm_any_from_bool",
                    "Str" => "alm_any_from_str",
                    other => panic!("{name}: any-pack elem clause {other:?} is not a pack face"),
                });
            }
            // The get's symbol: the elem clause and the key's kind.
            "table-get" => {
                let key = key_reg(tail);
                let skey = skeys.contains_key(&key);
                got.call(match (elem_clause(tail), skey) {
                    ("Any", false) => "alm_tbl_get_any",
                    ("Any", true) => "alm_tbl_get_any_skey",
                    (_, false) => "alm_tbl_get",
                    (_, true) => "alm_tbl_get_skey",
                });
            }
            // The set's symbol: the elem clause, the face, and the key's
            // kind — both integer and string keys split Handle vs Row.
            "table-set" => {
                let key = key_reg(tail);
                let skey = skeys.contains_key(&key);
                let elem = elem_clause(tail);
                let face = face_clause(tail);
                got.call(match (elem, face, skey) {
                    ("Any", _, false) => "alm_tbl_set_any",
                    ("Any", _, true) => "alm_tbl_set_any_skey",
                    (_, Some("row"), true) => "alm_tbl_set_row_skey",
                    (_, _, true) => "alm_tbl_set_skey",
                    (_, Some("row"), false) => "alm_tbl_set_row",
                    (_, _, false) => "alm_tbl_set",
                });
            }
            // The fast store: the row prints at every layout (law 2);
            // dense contributes 0 calls, sparse 1. Either way its
            // `cont bN` clause is one `br` the skeleton counts (law 1).
            "table-set-fast" => {
                got.fast_rows += 1;
                let Some((_, after_layout)) = tail.split_once(" layout ") else {
                    panic!("{name}: a table-set-fast row without its layout clause: {tail:?}");
                };
                let layout = after_layout.split(' ').next().unwrap_or("");
                match layout {
                    "dense" => {}
                    "sparse" => {
                        let elem = elem_clause(tail);
                        let face = face_clause(tail);
                        got.call(match (elem, face) {
                            ("Any", _) => "alm_tbl_set_any",
                            (_, Some("row")) => "alm_tbl_set_row",
                            _ => "alm_tbl_set",
                        });
                    }
                    other => panic!("{name}: unknown fast-store layout {other:?}"),
                }
            }
            // One call, however long the keeps list (law 2).
            "table-free" => match tail.split_once(" keep ") {
                None => got.call("alm_tbl_free"),
                Some((_, keeps)) => {
                    let count = keeps.split(", ").count();
                    if count == 1 {
                        got.call("alm_tbl_free_except");
                    } else {
                        got.call("alm_tbl_free_except_n");
                    }
                }
            },
            // The conditional families (law 3).
            "int-div" | "mod" => {
                let face = elem_clause(tail);
                let literal = tail
                    .split_once(" : ")
                    .and_then(|(_, after)| after.split_once(" #"))
                    .and_then(|(_, k)| k.parse::<i64>().ok());
                if face == "Int" && !matches!(literal, Some(k) if k != 0) {
                    got.call("alm_div_zero_guard");
                }
            }
            "less" | "leq" | "geq" | "eq" => {
                if elem_clause(tail) == "Any" {
                    got.call("alm_any_eq");
                }
            }
            // One row, many calls: k print_* + (k−1) sep + one nl.
            "print" => {
                let operands: Vec<&str> = tail.split(", ").collect();
                let k = operands.len();
                for (i, operand) in operands.iter().enumerate() {
                    if i > 0 {
                        got.call("alm_print_sep");
                    }
                    let ty = operand.rsplit(':').next().unwrap_or("");
                    got.call(match ty {
                        "Int" | "Unknown" => "alm_print_int",
                        "Float" => "alm_print_float",
                        "Bool" => "alm_print_bool",
                        "Str" => "alm_print_string",
                        "Any" => "alm_any_print",
                        other => {
                            panic!("{name}: a print operand of {other:?} — the backend refuses it")
                        }
                    });
                }
                got.call("alm_print_nl");
                let _ = k;
            }
            other => panic!("{name}: the dump printed an unknown family {other:?}"),
        }
        let _ = target;
    }

    // Law 1: the entry prologue is a backend fact, never a dump row;
    // every fast store's `cont bN` clause is its continuation jump.
    got.brs += 1 + got.fast_rows;

    if got.calls != sk.calls
        || got.brs != sk.brs
        || got.rets != sk.rets
        || got.phis != sk.phis
        || got.symbols != sk.symbols
    {
        panic!(
            "{name}: the renderer and the projection disagree — one is \
             wrong; with ll_locks and lower_skeleton green the projection \
             stands and the renderer drifted\n  \
             dump : calls {} brs {} rets {} phis {}\n  \
             skel : calls {} brs {} rets {} phis {}\n  \
             dump symbols: {:?}\n  \
             skel symbols: {:?}",
            got.calls,
            got.brs,
            got.rets,
            got.phis,
            sk.calls,
            sk.brs,
            sk.rets,
            sk.phis,
            got.symbols,
            sk.symbols,
        );
    }
}

/// The `elem` clause of a row's tail — the name after ` : elem `, or,
/// for the clause rows that carry no `elem` word (arithmetic,
/// comparisons, `int-div`/`mod`), the name after ` : `.
fn elem_clause(tail: &str) -> &str {
    let after = match tail.split_once(" : elem ") {
        Some((_, after)) => after,
        None => match tail.split_once(" : ") {
            Some((_, after)) => after,
            None => panic!("a row without its elem clause: {tail:?}"),
        },
    };
    after.split(' ').next().unwrap_or("")
}

/// The face clause, `Some("row"|"handle")` when present — law 8: an
/// absent attribute prints nothing, so its absence reads as `None`.
fn face_clause(tail: &str) -> Option<&str> {
    let (_, after) = tail.split_once(" face ")?;
    Some(after.split(' ').next().unwrap_or(""))
}

/// The key register inside `%vTb[%vK]`.
fn key_reg(tail: &str) -> String {
    let open = tail.find('[').expect("a table row names its key");
    let close = tail[open..].find(']').expect("the key's bracket closes");
    tail[open + 1..open + close].to_string()
}
