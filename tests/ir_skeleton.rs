//! L7.1's reader pin (`L7_BRIEF_7.1.md` §2C): the skeleton projection
//! of the locks and of the oracle's fresh IR, against the census
//! `L7_HARNESS.md` §4.4 pre-registered.

mod common;

use std::collections::BTreeMap;

/// `L7_HARNESS.md` §4.4, pre-registered: (symbol, cases, calls).
const CENSUS: &[(&str, usize, usize)] = &[
    ("alm_print_nl", 297, 975),
    ("alm_tbl_get", 210, 942),
    ("alm_print_int", 258, 913),
    ("alm_tbl_set", 201, 769),
    ("alm_tbl_new", 257, 769),
    ("alm_tbl_free", 255, 577),
    ("alm_print_sep", 62, 238),
    ("alm_tbl_set_row", 63, 176),
    ("alm_tbl_get_skey", 53, 157),
    ("alm_tbl_set_skey", 52, 149),
    ("alm_tbl_reserve", 50, 132),
    ("alm_tbl_len", 51, 70),
    ("sys_alloc_count", 79, 185),
    ("alm_tbl_get_any", 33, 79),
    ("alm_print_string", 32, 112),
    ("alm_any_print", 28, 53),
    ("alm_tbl_set_any", 22, 59),
    ("alm_any_from_int", 18, 20),
    ("alm_print_float", 17, 70),
    ("alm_print_bool", 15, 65),
    ("alm_tbl_free_except", 14, 18),
    ("alm_any_from_float", 11, 11),
    ("alm_tbl_reserve_widened", 11, 18),
    ("alm_any_from_str", 10, 14),
    ("alm_div_zero_guard", 9, 21),
    ("alm_str_key", 8, 16),
    ("alm_str_concat", 7, 17),
    ("alm_str_len", 5, 8),
    ("alm_any_len", 4, 5),
    ("alm_any_from_bool", 3, 3),
    ("alm_any_eq", 2, 6),
    ("alm_assert_guard", 2, 4),
    ("alm_coro_resume", 1, 1),
    ("alm_coro_yield", 1, 1),
    ("alm_error_raise", 1, 1),
    ("alm_str_tonumber", 1, 1),
    ("alm_tbl_get_any_skey", 1, 3),
    ("alm_tbl_set_any_skey", 1, 2),
];

fn lock_names() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(common::locks_dir())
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

#[test]
fn lock_skeleton_reader_agrees_with_known_counts() {
    let s = common::lock_skeleton("24_pin_ctor_temp_lifetime");
    assert_eq!(s.calls, 21, "24 calls");
    assert_eq!(s.lines.len(), 26, "24 kept lines");
    for (sym, n) in [
        ("alm_tbl_free", 3),
        ("alm_tbl_set", 6),
        ("alm_tbl_new", 3),
        ("alm_tbl_get", 3),
        ("alm_print_int", 3),
        ("alm_print_nl", 3),
    ] {
        assert_eq!(s.symbols.get(sym), Some(&n), "24 {sym}");
    }
    assert_eq!((s.brs, s.rets, s.phis), (3, 1, 1), "24 br/ret/phi");

    let s = common::lock_skeleton("30_pin_cond_arm_temps");
    assert_eq!(s.calls, 35, "30 calls");
    assert_eq!(s.lines.len(), 52, "30 kept lines");
    for (sym, n) in [
        ("alm_tbl_free", 6),
        ("alm_tbl_set", 6),
        ("alm_tbl_new", 6),
        ("alm_tbl_get", 6),
        ("sys_alloc_count", 1),
    ] {
        assert_eq!(s.symbols.get(sym), Some(&n), "30 {sym}");
    }
    assert_eq!((s.brs, s.rets, s.phis), (13, 1, 3), "30 br/ret/phi");

    let s = common::lock_skeleton("38_pin_row_housing_origin_spare");
    assert_eq!(s.calls, 27, "38 calls");
    assert_eq!(s.lines.len(), 29, "38 kept lines");
    for (sym, n) in [
        ("alm_tbl_free", 1),
        ("alm_tbl_free_except", 1),
        ("alm_tbl_set", 3),
        ("alm_tbl_set_row", 3),
        ("alm_tbl_new", 4),
        ("alm_tbl_get", 5),
    ] {
        assert_eq!(s.symbols.get(sym), Some(&n), "38 {sym}");
    }
    assert_eq!((s.brs, s.rets, s.phis), (1, 1, 0), "38 br/ret/phi");
}

#[test]
fn exe_locks_scope_out_the_main_wrapper() {
    for name in [
        "ffi_mint_reserve_roundtrip",
        "ffi_mint_escape_by_move",
        "ffi_sizeof_roundtrip",
        "ffi_second_writer_skip",
    ] {
        let s = common::lock_skeleton(name);
        assert!(
            !s.lines.iter().any(|line| line.contains("alm_exec")),
            "{name}: @main leaked into the skeleton: {:?}",
            s.lines
        );
        assert!(
            !s.symbols.contains_key("alm_exec"),
            "{name}: @main's call to @alm_exec was counted"
        );
    }
}

#[test]
fn the_lock_census_is_what_was_measured() {
    let names = lock_names();
    assert_eq!(names.len(), 321, "the lock directory's size moved");
    let clean: Vec<&String> = names
        .iter()
        .filter(|n| !common::LEN_FAMILY_LOCKS.contains(&n.as_str()))
        .collect();
    // [unhook 14.2] The orphan rejoined: len_reserve_default_surface's
    // case lives in alm's corpus, so the trustworthy set is 311 + 1 and
    // its lock's skeleton rides the census below.
    assert_eq!(clean.len(), 312, "the trustworthy set moved");

    let mut total_calls = 0;
    let mut total_brs = 0;
    let mut total_rets = 0;
    let mut total_phis = 0;
    let mut total_lines = 0;
    let mut cases: BTreeMap<String, usize> = BTreeMap::new();
    let mut calls: BTreeMap<String, usize> = BTreeMap::new();
    let mut strregs = 0;
    let mut arg_kinds = 0;
    for name in clean {
        let s = common::lock_skeleton(name);
        total_calls += s.calls;
        total_brs += s.brs;
        total_rets += s.rets;
        total_phis += s.phis;
        total_lines += s.lines.len();
        if s.strreg.is_some() {
            strregs += 1;
        }
        if s.arg_kind.is_some() {
            arg_kinds += 1;
        }
        for (sym, n) in &s.symbols {
            *cases.entry(sym.clone()).or_default() += 1;
            *calls.entry(sym.clone()).or_default() += *n;
        }
    }

    assert_eq!(total_calls, 6_660, "calls");
    assert_eq!(total_brs, 1_784, "br");
    assert_eq!(total_rets, 312, "ret ptr");
    assert_eq!(total_phis, 562, "phi");
    assert_eq!(total_lines, 9_318, "kept lines");
    assert_eq!(strregs, 52, ".alm_strreg");
    assert_eq!(arg_kinds, 312, "@alm_arg_kind");
    assert_eq!(cases.len(), 38, "the symbol set moved: {cases:?}");

    for (sym, c, n) in CENSUS {
        assert_eq!(cases.get(*sym).copied().unwrap_or(0), *c, "{sym} cases");
        assert_eq!(calls.get(*sym).copied().unwrap_or(0), *n, "{sym} calls");
    }
    assert!(
        cases
            .keys()
            .all(|s| CENSUS.iter().any(|(n, _, _)| *n == s.as_str())),
        "extra symbols: {:?}",
        cases
            .keys()
            .filter(|s| !CENSUS.iter().any(|(n, _, _)| *n == s.as_str()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn the_len_family_locks_are_not_the_oracles() {
    // [unhook 14.2] The drift receipt, inverted to the current truth:
    // alm's len locks are the 13.0 run-surface mints in alm's own lock
    // store — the run law's `border_set` is in them and the pre-13.0
    // `_ns`/`_b` symbol duplicates are not. The frozen oracle compiles
    // the same bytes on the default surface (its argv never carries
    // `--len`) and mints no border law at all — the run surface is
    // alm-only, and this pin keeps that boundary visible until the
    // oracle targets retire.
    let lock = common::lock_skeleton_lenient("len_runtime_border");
    for (sym, n) in [
        ("alm_tbl_border_set", 1),
        ("alm_tbl_set", 5),
        ("alm_tbl_reserve", 1),
    ] {
        assert_eq!(lock.symbols.get(sym), Some(&n), "lock {sym}");
    }
    assert!(
        !lock.symbols.contains_key("alm_tbl_reserve_ns"),
        "lock alm_tbl_reserve_ns"
    );
    assert!(
        !lock.symbols.contains_key("alm_tbl_set_b"),
        "lock alm_tbl_set_b"
    );

    let name = "len_runtime_border.lua";
    let source = std::fs::read_to_string(common::cases_dir().join(name))
        .unwrap_or_else(|e| panic!("{name} unreadable: {e}"));
    let fresh = common::oracle_ir(name, &source);
    let oracle = common::ll_skeleton(&fresh);
    for (sym, n) in [("alm_tbl_reserve", 1), ("alm_tbl_set", 4)] {
        assert_eq!(oracle.symbols.get(sym), Some(&n), "oracle {sym}");
    }
    assert!(
        !oracle.symbols.contains_key("alm_tbl_border_set"),
        "the oracle minted the run law's border_set"
    );
}

#[test]
fn every_lock_is_one_program() {
    let names = lock_names();
    assert_eq!(names.len(), 321);
    for name in &names {
        let _ = common::lock_skeleton_lenient(name);
    }
    println!(
        "{} locks, each one program's IR; every case is in alm's corpus",
        names.len()
    );
}

#[test]
fn the_skeleton_carries_operands_and_immediates() {
    let s = common::lock_skeleton("38_pin_row_housing_origin_spare");
    for line in [
        "call @alm_tbl_set_row %v1 0 %v2",
        "call @alm_tbl_get %v15 %v1 0 8",
        "call @alm_tbl_new %v1 8 138",
    ] {
        assert!(
            s.lines.iter().any(|l| l == line),
            "missing {line:?} in {:?}",
            s.lines
        );
    }

    let s = common::lock_skeleton("assert_fail_msg");
    assert!(
        s.lines
            .iter()
            .any(|l| l == "call @alm_assert_guard %v1 %v6"),
        "assert guard resolved too little or too much: {:?}",
        s.lines
    );

    let s = common::lock_skeleton("strkey_one_empty");
    assert!(
        s.lines
            .iter()
            .any(|l| l == "call @alm_any_from_int %v43 42"),
        "the 42 literal did not reach the call: {:?}",
        s.lines
    );
}
