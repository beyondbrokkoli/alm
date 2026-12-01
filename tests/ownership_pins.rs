//! The exit-fate pins (L6_DESIGN.md §6): the hand-written programs of
//! `L6_PORT_MAP.md` §7, each asserting what the organ's law says —
//! derived from its code, never from a run — and carrying the oracle's
//! own count for its source (L6_HARNESS.md §3). The temp-fate programs
//! (T1–T9, 6.1), the scope-death and root-drain programs (S1–S9, 6.2),
//! and the return and break edge programs (E1–E9, 6.3). Facts are
//! addressed through the rendered dump: a section by name, a statement
//! by line, a ctor site by the line it was born on — never a raw id.
//! Where two ctors share a line (T9, L1 and its control, E5 and the
//! corpus break twin) the pin destructures the statement to the ctor
//! nodes, or reads the sites born on the line.
//!
//! The one lease, `known_lease/field-obj-arm-scan`, asserts the
//! correct behaviour under `common::xfail`: it must fail until the
//! chartered fix, and a pass fails the run.

mod common;

use alm::ast::{BinOp, Expr, NodeId, Stmt};
use alm::shape::ShapeFacts;
use common::{
    analyze_with_lever, cases_dir, count_exit_families, ir_skeleton, lowered, oracle_exit_counts,
    oracle_verdict, section, site_of, xfail,
};

const T1: &str = "local f = function() return {1, 2} end\n\
                  print(f()[0])\n\
                  print(({3, 4})[0])\n\
                  local g = function(x) print(x[0]) end\n\
                  g({9, 8})\n";

const T2: &str = "local t = {1, 2}\n\
                  local u = {3}\n\
                  t = {4}\n\
                  print(t[0] + u[0])\n";

const T3: &str = "local flag = ({1})[0]\n\
                  print(flag)\n";

const T4: &str = "print(#{10, 20})\n\
                  local a = {}\n\
                  print(a == {})\n";

const T5: &str = "local carrier = {{9}}\n\
                  local mv = function(x) carrier[1] = x end\n\
                  mv({7, 8})\n\
                  local br = function(x) return x end\n\
                  br({5})\n\
                  local st = function(t) t[9] = 1 end\n\
                  st({})\n";

const T6: &str = "print(({1})[0] == 1 and ({2})[0] == 2)\n\
                  print(({1})[0] == 9 or ({2})[0] == 2)\n";

const T7: &str = "if ({1})[0] == 1 then print(9) end\n\
                  local i = 0\n\
                  while ({5})[i] == 5 do i = i + 1 end\n";

const T8: &str = "local outer = function()\n\
                  \x20   local inner = function()\n\
                  \x20       print(({7})[0])\n\
                  \x20   end\n\
                  \x20   inner()\n\
                  \x20   print(({8})[0])\n\
                  end\n";

const T9: &str = "print({{1}} == {{2}})\n";

/// The leased shape: the record hangs off a `Field`'s obj.
const L1: &str = "local r = ({ n = 1 == 1 and ({1})[0] == 1 }).n\n\
                  print(r)\n";

/// The same record bound directly — the lease's control.
const L1_CONTROL: &str = "local r = { n = 1 == 1 and ({1})[0] == 1 }\n\
                          print(r.n)\n";

/// One entry line of a temp-frees section — `  @line L sites [a b]`
/// — as `(line, freed sites)`.
fn temp_entries(dump: &str, name: &str) -> Vec<(u32, Vec<usize>)> {
    section(dump, name)
        .iter()
        .map(|line| {
            let (at, list) = line
                .trim()
                .strip_prefix("@line ")
                .and_then(|rest| rest.split_once(" sites ["))
                .unwrap_or_else(|| panic!("not a temp-frees entry: {line:?}"));
            let list = list
                .strip_suffix(']')
                .unwrap_or_else(|| panic!("the entry's site list closes: {line:?}"));
            let sites = if list.is_empty() {
                Vec::new()
            } else {
                list.split(' ')
                    .map(|s| s.parse().expect("a site id"))
                    .collect()
            };
            (at.parse().expect("a line number"), sites)
        })
        .collect()
}

/// The lines carrying an entry in a temp-frees section, in dump order.
fn temp_lines(dump: &str, name: &str) -> Vec<u32> {
    temp_entries(dump, name)
        .iter()
        .map(|(line, _)| *line)
        .collect()
}

/// The sites freed under the one entry at `line`.
fn temp_sites_at(dump: &str, name: &str, line: u32) -> Vec<usize> {
    let mut at: Vec<Vec<usize>> = temp_entries(dump, name)
        .into_iter()
        .filter(|(at, _)| *at == line)
        .map(|(_, sites)| sites)
        .collect();
    assert_eq!(
        at.len(),
        1,
        "exactly one {name} entry sits at line {line}:\n{}",
        section(dump, name).join("\n")
    );
    at.remove(0)
}

/// Every site whose ctor was born at `line` — the `  site N @line L`
/// rows — in site order.
fn sites_born_at(dump: &str, line: u32) -> Vec<usize> {
    dump.lines()
        .filter_map(|row| {
            let (site, rest) = row.strip_prefix("  site ")?.split_once(" @line ")?;
            let born = rest.split_once(' ')?.0;
            (born.parse::<u32>() == Ok(line)).then(|| site.parse().expect("a site id"))
        })
        .collect()
}

/// The site born at `line`, where the program keeps one ctor per line.
fn site_born_at(dump: &str, line: u32) -> usize {
    let mut born = sites_born_at(dump, line);
    assert_eq!(born.len(), 1, "exactly one ctor is born at line {line}");
    born.remove(0)
}

/// The right operand of the record's `and`, and the ctor it indexes:
/// the arm key the law wants, and the site it must free. Both L1
/// programs hold the same record.
fn leased_arm(record: &Expr) -> (NodeId, NodeId) {
    let Expr::TableCtor { entries, .. } = record else {
        panic!("the program builds one record ctor");
    };
    let Expr::BinaryOp {
        op: BinOp::And,
        right,
        ..
    } = &entries[0].1
    else {
        panic!("the record's field is an `and`");
    };
    let Expr::BinaryOp { left, .. } = right.as_ref() else {
        panic!("the right operand is a comparison");
    };
    let Expr::Index { obj, .. } = left.as_ref() else {
        panic!("the comparison's left side is an index");
    };
    (right.id(), obj.id())
}

#[test]
fn t1_stmt_temp_index_base() {
    let (ast, facts) = common::facts_of(T1);
    let dump = alm::dump::render_shape(&facts, &ast);
    // Print / Expr statements scan with `Dies`, and the Index arm
    // always rescans obj and key with `Dies`: line 2 frees the ctor
    // the inlined `f` returns (born on line 1), lines 3 and 5 the ctor
    // each indexes or passes read-only. The two bindings' fn literals
    // plan no temp of their own.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [2, 3, 5]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 2),
        [site_born_at(&dump, 1)]
    );
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 3),
        [site_born_at(&dump, 3)]
    );
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 5),
        [site_born_at(&dump, 5)]
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_eq!(
        oracle_exit_counts("t1_stmt_temp_index_base.lua", T1).stmt_temp,
        3
    );
    assert_ir_skeleton("t1_stmt_temp_index_base.lua", T1);
}

#[test]
fn t2_ctor_escapes_into_binding() {
    let (ast, facts) = common::facts_of(T2);
    let dump = alm::dump::render_shape(&facts, &ast);
    // LocalDecl and Assignment scan with `Escapes`: a ctor that lands
    // in a binding is the binding's to free at root exit (6.2), never
    // a temp.
    assert!(section(&dump, "stmt-temp-frees").is_empty());
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_eq!(
        oracle_exit_counts("t2_ctor_escapes_into_binding.lua", T2).stmt_temp,
        0
    );
    assert_ir_skeleton("t2_ctor_escapes_into_binding.lua", T2);
}

#[test]
fn t3_index_base_scans_as_dies() {
    let (ast, facts) = common::facts_of(T3);
    let dump = alm::dump::render_shape(&facts, &ast);
    // The Index arm hands its obj `Dies` whatever fate the statement
    // was scanned with — here `Escapes`, because the value lands in a
    // binding. Reading the binding back frees nothing.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [1]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 1),
        [site_born_at(&dump, 1)]
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_eq!(
        oracle_exit_counts("t3_index_base_scans_as_dies.lua", T3).stmt_temp,
        1
    );
    assert_ir_skeleton("t3_index_base_scans_as_dies.lua", T3);
}

#[test]
fn t4_len_and_binary_operands() {
    let (ast, facts) = common::facts_of(T4);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A unary operand and a comparison's two sides scan with `Dies`:
    // the ctor under `#` dies with the length, the one compared
    // against `a` with the comparison. `a`'s own ctor escapes.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [1, 3]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 1),
        [site_born_at(&dump, 1)]
    );
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 3),
        [site_born_at(&dump, 3)]
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_eq!(
        oracle_exit_counts("t4_len_and_binary_operands.lua", T4).stmt_temp,
        2
    );
    assert_ir_skeleton("t4_len_and_binary_operands.lua", T4);
}

#[test]
fn t5_call_arg_fates() {
    let (ast, facts) = common::facts_of(T5);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A call argument takes the callee's parameter fate: `mv`'s
    // parameter moves, so line 3 frees nothing; `br` returns its
    // parameter and the argument is not a bare name — `Dies`; `st`'s
    // parameter is plain — `Dies`.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [5, 7]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 5),
        [site_born_at(&dump, 5)]
    );
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 7),
        [site_born_at(&dump, 7)]
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_eq!(oracle_exit_counts("t5_call_arg_fates.lua", T5).stmt_temp, 2);
    assert_ir_skeleton("t5_call_arg_fates.lua", T5);
}

#[test]
fn t6_and_or_arm_law() {
    let (ast, facts) = common::facts_of(T6);
    let dump = alm::dump::render_shape(&facts, &ast);
    // The statement scan never descends an `and`/`or`; the arm planner
    // keys each operand by its own expression — two per line here —
    // and frees the operand's ctor.
    assert!(section(&dump, "stmt-temp-frees").is_empty());
    let arms = temp_entries(&dump, "arm-temp-frees");
    let lines: Vec<u32> = arms.iter().map(|(line, _)| *line).collect();
    assert_eq!(lines, [1, 1, 2, 2]);
    for (line, sites) in &arms {
        assert_eq!(sites.len(), 1, "one site per operand — its own ctor");
        assert!(
            sites_born_at(&dump, *line).contains(&sites[0]),
            "line {line}'s operand frees a ctor born on that line"
        );
    }
    let mut freed: Vec<usize> = arms
        .iter()
        .flat_map(|(_, sites)| sites.iter().copied())
        .collect();
    freed.sort_unstable();
    freed.dedup();
    assert_eq!(freed.len(), 4, "the four operands free four distinct ctors");
    let oracle = oracle_exit_counts("t6_and_or_arm_law.lua", T6);
    assert_eq!(oracle.arm_temp, 4);
    assert_eq!(oracle.stmt_temp, 0);
    assert_ir_skeleton("t6_and_or_arm_law.lua", T6);
}

#[test]
fn t7_cond_temps() {
    let (ast, facts) = common::facts_of(T7);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A condition frees its temps where its value is consumed: the If
    // and the While are each keyed by their own statement. The branch
    // body and the loop body plan nothing.
    assert_eq!(temp_lines(&dump, "cond-temp-frees"), [1, 3]);
    assert_eq!(
        temp_sites_at(&dump, "cond-temp-frees", 1),
        [site_born_at(&dump, 1)]
    );
    assert_eq!(
        temp_sites_at(&dump, "cond-temp-frees", 3),
        [site_born_at(&dump, 3)]
    );
    assert!(section(&dump, "stmt-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    let oracle = oracle_exit_counts("t7_cond_temps.lua", T7);
    assert_eq!(oracle.cond_temp, 2);
    assert_eq!(oracle.stmt_temp, 0);
    assert_ir_skeleton("t7_cond_temps.lua", T7);
}

#[test]
fn t8_fn_bodies_replan_recursively() {
    let (ast, facts) = common::facts_of(T8);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A fn literal's body is re-planned recursively, so the nested
    // literal's print (line 3) and the outer body's (line 6) each free
    // the ctor they index.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [3, 6]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 3),
        [site_born_at(&dump, 3)]
    );
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 6),
        [site_born_at(&dump, 6)]
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_eq!(
        oracle_exit_counts("t8_fn_bodies_replan_recursively.lua", T8).stmt_temp,
        2
    );
    assert_ir_skeleton("t8_fn_bodies_replan_recursively.lua", T8);
}

#[test]
fn t9_deepfree_pruning() {
    let (ast, facts) = common::facts_of(T9);
    let dump = alm::dump::render_shape(&facts, &ast);
    // Two ctors share the line, so the sites come from the nodes. Both
    // operands scan with `Dies` and collect all four ctors — the outer
    // ones and the rows they hold; prune_deepfree_children then drops
    // every site another collected site deep-frees.
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [1]);
    let Stmt::Print { exprs, .. } = &ast[0] else {
        panic!("the program is one print")
    };
    let Expr::BinaryOp { left, right, .. } = &exprs[0] else {
        panic!("it prints a comparison of two ctors")
    };
    fn row(side: &Expr) -> &Expr {
        match side {
            Expr::TableCtor { entries, .. } if entries.len() == 1 => &entries[0].1,
            _ => panic!("each side is a ctor holding one row"),
        }
    }
    let (outer_l, outer_r) = (left.as_ref(), right.as_ref());
    let (inner_l, inner_r) = (row(outer_l), row(outer_r));
    assert_eq!(
        facts.stmt_temp_frees.len(),
        1,
        "one key — the print statement"
    );
    let freed = facts
        .stmt_temp_frees
        .get(&ast[0].id())
        .expect("the print statement frees its temps");
    assert_eq!(freed.len(), 2, "exactly the two outer ctors survive");
    assert!(freed.contains(&site_of(&facts, outer_l.id())));
    assert!(freed.contains(&site_of(&facts, outer_r.id())));
    assert!(
        !freed.contains(&site_of(&facts, inner_l.id())),
        "the left row dies with its parent's deep free"
    );
    assert!(
        !freed.contains(&site_of(&facts, inner_r.id())),
        "the right row dies with its parent's deep free"
    );
    assert!(section(&dump, "cond-temp-frees").is_empty());
    assert!(section(&dump, "arm-temp-frees").is_empty());
    assert_eq!(
        oracle_exit_counts("t9_deepfree_pruning.lua", T9).stmt_temp,
        1
    );
    assert_ir_skeleton("t9_deepfree_pruning.lua", T9);
}

/// The sites an expression's arm entry frees — `None` when no entry
/// is keyed there.
fn arm_frees(facts: &ShapeFacts, operand: NodeId) -> Option<&[usize]> {
    facts.arm_temp_frees.get(&operand).map(Vec::as_slice)
}

#[test]
fn l1_control_arm_temp_under_record_ctor() {
    let (ast, facts) = common::facts_of(L1_CONTROL);
    let Stmt::LocalDecl { exprs, .. } = &ast[0] else {
        panic!("the program is one local declaration")
    };
    let (operand, ctor) = leased_arm(&exprs[0]);
    // The record escapes into the binding — no stmt temp — and the
    // `and` under its field is still arm-scanned: the right operand is
    // keyed, freeing the ctor it indexes.
    assert!(facts.stmt_temp_frees.is_empty());
    assert_eq!(
        arm_frees(&facts, operand),
        Some(&[site_of(&facts, ctor)][..])
    );
    assert_eq!(facts.arm_temp_frees.len(), 1);
    assert!(facts.cond_temp_frees.is_empty());
    let oracle = oracle_exit_counts("l1_control_arm_temp_under_record_ctor.lua", L1_CONTROL);
    assert_eq!(oracle.arm_temp, 1);
    assert_eq!(oracle.stmt_temp, 0);
    assert_ir_skeleton("l1_control_arm_temp_under_record_ctor.lua", L1_CONTROL);
}

#[test]
fn l1_lease_field_obj_arm_scan() {
    // The analysis and the oracle's count run outside the lease, so a
    // panic there is an ordinary failure.
    let (ast, facts) = common::facts_of(L1);
    let Stmt::LocalDecl { exprs, .. } = &ast[0] else {
        panic!("the program is one local declaration")
    };
    let Expr::Field { obj, .. } = &exprs[0] else {
        panic!("the initializer reads a field off a record ctor")
    };
    // The Field arm hands its obj `Dies`: the record itself is a stmt
    // temp of the declaration.
    let record = [site_of(&facts, obj.id())];
    assert_eq!(
        facts.stmt_temp_frees.get(&ast[0].id()).map(Vec::as_slice),
        Some(&record[..])
    );
    assert_eq!(facts.stmt_temp_frees.len(), 1);
    assert!(facts.cond_temp_frees.is_empty());
    // (The oracle's arm count here is the bug's own number — it is
    // deliberately not asserted.)
    assert_eq!(
        oracle_exit_counts("l1_field_obj_arm_scan.lua", L1).stmt_temp,
        1
    );
    let (operand, ctor) = leased_arm(obj);
    let site = [site_of(&facts, ctor)];
    xfail("field-obj-arm-scan", || {
        assert_eq!(
            arm_frees(&facts, operand),
            Some(&site[..]),
            "the right operand of the `and` is arm-keyed, freeing its ctor's site"
        );
    });
}

// — 6.2: scope death and the root drain (`L6_PORT_MAP.md` §7). The
// programs keep their own line numbers: the pins name statements by
// line.

const S1: &str = "do
    local t = {}
    t[0] = 1
    print(t[0])
end
";

const S2: &str = "local i = 0
while i < 2 do
    local t = {}
    t[0] = i
    print(t[0])
    i = i + 1
end
";

const S3: &str = "if 1 < 2 then
    local t = {}
    t[0] = 1
    print(t[0])
end
";

const S4: &str = "local t = {5, 6}
local u = {7}
print(t[0] + u[0])
";

/// S5 with a second read of the row after its housing died.
const S6: &str = "local a = {{1, 2}, {3}}
do
    local t = {}
    t[0] = a[0]
    print(t[0][0])
end
print(a[0][0])
";

const S8: &str = "do
    local mix_base = {{9, 8}, {7}}
    local mix
    if 1 == 1 then mix = {99} else mix = mix_base[0] end
    print(mix[0])
end
";

const S9: &str = "local mix_base = {{9, 8}, {7}}
local mix
if 1 == 1 then mix = {99} else mix = mix_base[0] end
print(mix[0])
";

/// S5 on its own: the first five lines of S6.
const S5: &str = "local a = {{1, 2}, {3}}
do
    local t = {}
    t[0] = a[0]
    print(t[0][0])
end
";

/// One exit free as the dump renders it: the carrier, the site it
/// frees — a ctor site or a row ghost, printed raw — and its keeps.
#[derive(Debug, PartialEq)]
struct Freed {
    site: usize,
    carrier: String,
    keeps: Vec<String>,
}

/// One arm-split free as the dump renders it. `at` is the scope key —
/// the owning statement's line and its arm — on a do-exit entry, and
/// `None` on the root drain's.
#[derive(Debug, PartialEq)]
struct ArmSplit {
    at: Option<(u32, u8)>,
    carrier: String,
    tag: String,
    nothing_on: bool,
    keeps: Vec<String>,
}

/// An entry line split at its `keeps:` field: what precedes it, and
/// the keeps as rendered (names, `ghost N`) — empty when none.
fn keeps_field(line: &str) -> (&str, Vec<String>) {
    let (head, keeps) = line
        .trim()
        .rsplit_once("keeps:")
        .unwrap_or_else(|| panic!("not an exit-fate entry: {line:?}"));
    let keeps = keeps.trim();
    (
        head.trim_end(),
        if keeps.is_empty() {
            Vec::new()
        } else {
            keeps.split(", ").map(str::to_string).collect()
        },
    )
}

/// A do-exit entry — `  @line L arm K site S carrier keeps: …` — as
/// the scope's line, its arm, and the free.
fn do_exit_entry(line: &str) -> (u32, u8, Freed) {
    let (head, keeps) = keeps_field(line);
    let (scope, rest) = head
        .strip_prefix("@line ")
        .and_then(|rest| rest.split_once(" arm "))
        .unwrap_or_else(|| panic!("not a do-exit entry: {line:?}"));
    let (arm, rest) = rest.split_once(" site ").expect("the freed site");
    let (site, carrier) = rest.split_once(' ').expect("the carrier");
    (
        scope.parse().expect("a line number"),
        arm.parse().expect("an arm"),
        Freed {
            site: site.parse().expect("a site id"),
            carrier: carrier.to_string(),
            keeps,
        },
    )
}

/// A root-drain entry — `  site S carrier keeps: …`.
fn root_exit_entry(line: &str) -> Freed {
    let (head, keeps) = keeps_field(line);
    let (site, carrier) = head
        .strip_prefix("site ")
        .and_then(|rest| rest.split_once(' '))
        .unwrap_or_else(|| panic!("not a root-exit entry: {line:?}"));
    Freed {
        site: site.parse().expect("a site id"),
        carrier: carrier.to_string(),
        keeps,
    }
}

/// An arm-split entry — `[`@line L arm K `]carrier tag T
/// nothing_on=B keeps: …`: the scope key on a do-exit entry, none on
/// the root drain's.
fn arm_split_entry(line: &str) -> ArmSplit {
    let (head, keeps) = keeps_field(line);
    let (at, rest) = match head.strip_prefix("@line ") {
        Some(rest) => {
            let (scope, rest) = rest.split_once(" arm ").expect("the scope's arm");
            let (arm, rest) = rest.split_once(' ').expect("the carrier");
            (
                Some((
                    scope.parse().expect("a line number"),
                    arm.parse().expect("an arm"),
                )),
                rest,
            )
        }
        None => (None, head),
    };
    let (carrier, rest) = rest.split_once(" tag ").expect("the join's tag");
    let (tag, nothing_on) = rest.split_once(" nothing_on=").expect("nothing_on");
    ArmSplit {
        at,
        carrier: carrier.to_string(),
        tag: tag.to_string(),
        nothing_on: nothing_on.parse().expect("a bool"),
        keeps,
    }
}

/// The do-exit frees under the scope at `line`, arm `arm` — empty
/// when that scope frees nothing (its key then prints no line).
fn do_exit_at(dump: &str, line: u32, arm: u8) -> Vec<Freed> {
    section(dump, "do-exit-frees")
        .iter()
        .filter_map(|entry| do_exit_entry(entry).into())
        .filter(|(at, k, _)| *at == line && *k == arm)
        .map(|(_, _, f)| f)
        .collect()
}

/// The root drain's frees, in name order.
fn root_exit(dump: &str) -> Vec<Freed> {
    section(dump, "root-exit-frees")
        .iter()
        .map(|entry| root_exit_entry(entry))
        .collect()
}

/// The arm-split frees under the scope at `line`, arm `arm`.
fn arm_do_exit_at(dump: &str, line: u32, arm: u8) -> Vec<ArmSplit> {
    section(dump, "arm-do-exit-frees")
        .iter()
        .map(|entry| arm_split_entry(entry))
        .filter(|split| split.at == Some((line, arm)))
        .collect()
}

/// The root drain's arm-split frees.
fn arm_root(dump: &str) -> Vec<ArmSplit> {
    section(dump, "arm-root-exit-frees")
        .iter()
        .map(|entry| arm_split_entry(entry))
        .collect()
}

/// A `local x = <expr>` statement's initializer.
fn initializer(stmt: &Stmt) -> &Expr {
    let Stmt::LocalDecl { exprs, .. } = stmt else {
        panic!("the statement is a local declaration")
    };
    &exprs[0]
}

/// The row ghosts a store at `line` houses — its row of the
/// `store-ghost-keeps` section.
fn ghosts_housed_at(dump: &str, line: u32) -> Vec<usize> {
    section(dump, "store-ghost-keeps")
        .iter()
        .filter_map(|row| {
            let (at, list) = row.trim().strip_prefix("@line ")?.split_once(" ghosts [")?;
            (at.parse::<u32>() == Ok(line)).then(|| {
                list.strip_suffix(']')
                    .expect("the ghost list closes")
                    .split(' ')
                    .filter(|g| !g.is_empty())
                    .map(|g| g.parse().expect("a ghost id"))
                    .collect::<Vec<_>>()
            })
        })
        .flatten()
        .collect()
}

#[test]
fn s1_do_plain_free() {
    let (ast, facts) = common::facts_of(S1);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A block's death plans its innermost scope — the Do's own — after
    // the body walk and before the pop: `t` dies there with its one
    // ctor, nothing kept. The root scope holds only `arg`, whose alias
    // is a root site and is filtered, so the drain frees nothing.
    assert!(
        matches!(&ast[0], Stmt::Do { .. }),
        "the program is one do block"
    );
    assert_eq!(facts.do_exit_frees.len(), 1, "one scope key — the block's");
    assert!(facts.do_exit_frees.contains_key(&(ast[0].id(), 0)));
    assert_eq!(
        do_exit_at(&dump, 1, 0),
        [Freed {
            site: site_born_at(&dump, 2),
            carrier: "t".into(),
            keeps: Vec::new(),
        }]
    );
    assert!(root_exit(&dump).is_empty());
    assert!(facts.root_exit_frees.is_empty());
    let oracle = oracle_exit_counts("s1_do_plain_free.lua", S1);
    assert_eq!((oracle.do_exit, oracle.root_exit), (1, 0));
    let mine = count_exit_families(&facts);
    assert_eq!((mine.do_exit, mine.root_exit), (1, 0));
    assert_ir_skeleton("s1_do_plain_free.lua", S1);
}

#[test]
fn s2_while_body_scope_free() {
    let (ast, facts) = common::facts_of(S2);
    let dump = alm::dump::render_shape(&facts, &ast);
    // The While arm plans inside `with_scope`, on every trip of the
    // latch loop: each trip re-plans the body scope under the one key
    // `(While, 0)`, and the insert replaces, so one fact stands. `i`
    // is a value kind: the root drain skips it.
    assert!(matches!(&ast[1], Stmt::While { .. }));
    assert_eq!(
        facts.do_exit_frees.len(),
        1,
        "one scope key — the loop body's"
    );
    assert!(facts.do_exit_frees.contains_key(&(ast[1].id(), 0)));
    assert_eq!(
        do_exit_at(&dump, 2, 0),
        [Freed {
            site: site_born_at(&dump, 3),
            carrier: "t".into(),
            keeps: Vec::new(),
        }]
    );
    assert!(root_exit(&dump).is_empty());
    let oracle = oracle_exit_counts("s2_while_body_scope_free.lua", S2);
    assert_eq!((oracle.do_exit, oracle.root_exit), (1, 0));
    let mine = count_exit_families(&facts);
    assert_eq!((mine.do_exit, mine.root_exit), (1, 0));
    assert_ir_skeleton("s2_while_body_scope_free.lua", S2);
}

#[test]
fn s3_if_arm_scope_free() {
    let (ast, facts) = common::facts_of(S3);
    let dump = alm::dump::render_shape(&facts, &ast);
    // Each arm is its own scope, planned as it closes: the then arm
    // (k = 0) frees `t`; the else arm (k = 1) owns nothing, and its key
    // still lands — with an empty list, which prints no line, so that
    // half reads off the map.
    assert!(matches!(&ast[0], Stmt::If { .. }));
    assert_eq!(
        do_exit_at(&dump, 1, 0),
        [Freed {
            site: site_born_at(&dump, 2),
            carrier: "t".into(),
            keeps: Vec::new(),
        }]
    );
    assert!(
        facts
            .do_exit_frees
            .get(&(ast[0].id(), 1))
            .is_some_and(|frees| frees.is_empty()),
        "the else arm's key lands with an empty list"
    );
    assert_eq!(
        facts.do_exit_frees.len(),
        2,
        "the then arm and the else arm"
    );
    assert!(root_exit(&dump).is_empty());
    let oracle = oracle_exit_counts("s3_if_arm_scope_free.lua", S3);
    assert_eq!((oracle.do_exit, oracle.root_exit), (1, 0));
    let mine = count_exit_families(&facts);
    assert_eq!((mine.do_exit, mine.root_exit), (1, 0));
    assert_ir_skeleton("s3_if_arm_scope_free.lua", S3);
}

#[test]
fn s4_root_drain() {
    let (ast, facts) = common::facts_of(S4);
    let dump = alm::dump::render_shape(&facts, &ast);
    // The root drain plans scope 0 once the walk is done: every
    // binding with a non-root alias frees, in name order (the dying
    // scope is a BTreeMap) — `t` then `u` — each with nothing kept. No
    // inner scope died on the way, so the do-exit map is empty.
    assert!(facts.do_exit_frees.is_empty());
    assert_eq!(
        root_exit(&dump),
        [
            Freed {
                site: site_born_at(&dump, 1),
                carrier: "t".into(),
                keeps: Vec::new(),
            },
            Freed {
                site: site_born_at(&dump, 2),
                carrier: "u".into(),
                keeps: Vec::new(),
            },
        ]
    );
    let oracle = oracle_exit_counts("s4_root_drain.lua", S4);
    assert_eq!((oracle.do_exit, oracle.root_exit), (2, 2));
    let mine = count_exit_families(&facts);
    assert_eq!((mine.do_exit, mine.root_exit), (2, 2));
    assert_ir_skeleton("s4_root_drain.lua", S4);
}

#[test]
fn s5_housed_origin_defers_fire_with_keeps() {
    let (ast, facts) = common::facts_of(S5);
    let dump = alm::dump::render_shape(&facts, &ast);
    let Stmt::Do { body, .. } = &ast[1] else {
        panic!("the program ends in a do block")
    };
    let a = site_of(&facts, initializer(&ast[0]).id());
    let t = site_of(&facts, initializer(&body[0]).id());
    let [ghost] = ghosts_housed_at(&dump, 4)[..] else {
        panic!("the store on line 4 houses one row")
    };
    // The store `t[0] = a[0]` houses the row ghost in `t`: it links
    // the row's site into t's `row_links`; t's own aliases stay its one
    // ctor, so nothing is mixed and nothing defers.
    // `housed_in_release` answers two different sets. At the block's
    // death t's release finds the ghost's base in t's *housing*: the
    // ghost is claimed, not spared, and t's free carries no keep. At
    // the root drain a's release set holds the row's site while a
    // houses nothing: the same ghost is *spared*, and a's free carries
    // it as its one keep. The block frees `t` alone — `a` is a root
    // binding — and the drain frees `a`.
    assert_eq!(
        do_exit_at(&dump, 2, 0),
        [Freed {
            site: t,
            carrier: "t".into(),
            keeps: Vec::new(),
        }]
    );
    assert_eq!(facts.do_exit_frees.len(), 1);
    assert_eq!(
        root_exit(&dump),
        [Freed {
            site: a,
            carrier: "a".into(),
            keeps: vec![format!("ghost {ghost}")],
        }]
    );
    let oracle = oracle_exit_counts("s5_housed_origin_defers_fire_with_keeps.lua", S5);
    assert_eq!((oracle.do_exit, oracle.root_exit), (2, 1));
    let mine = count_exit_families(&facts);
    assert_eq!((mine.do_exit, mine.root_exit), (2, 1));
    assert_ir_skeleton("s5_housed_origin_defers_fire_with_keeps.lua", S5);
}

#[test]
fn s6_scope_exit_claim_read_refused() {
    // The refusal the claim buys: after the block dies, the row `a[0]`
    // was released with its housing `t` (S5's claim), so reading it
    // through `a` again is a read of a claimed ghost.
    const REFUSED: &str = "line 7: Lifetime Error: this row was already released with its \
                           housing — read it through the housing's cell before it drops";
    let (ast, facts) = common::facts_with_diagnostics(S6);
    let refusals: Vec<String> = facts.diagnostics.iter().map(|d| d.render()).collect();
    assert_eq!(refusals, [REFUSED], "S6 is refused, once, at the read");
    // The exit planners ran all the same — they ride the tail whatever
    // the walk's outcome: the block's free of `t` and the drain's of
    // `a`, as in S5.
    let dump = alm::dump::render_shape(&facts, &ast);
    let Stmt::Do { body, .. } = &ast[1] else {
        panic!("the program's second statement is the do block")
    };
    let t = site_of(&facts, initializer(&body[0]).id());
    assert_eq!(
        do_exit_at(&dump, 2, 0)
            .iter()
            .map(|f| (f.site, f.carrier.as_str(), f.keeps.is_empty()))
            .collect::<Vec<_>>(),
        [(t, "t", true)]
    );
    let root = root_exit(&dump);
    assert_eq!(root.len(), 1);
    assert_eq!(root[0].carrier, "a");
    assert_eq!(
        root[0].keeps.len(),
        1,
        "a's free spares the housed row ghost, as in S5"
    );
    // The canonical path (front → splice → walk + checker → gate)
    // refuses with the same line.
    match analyze_with_lever(
        "s6_scope_exit_claim_read_refused.lua".into(),
        S6.into(),
        true,
    ) {
        Err((_stage, text)) => assert_eq!(text, REFUSED),
        Ok(dump) => panic!("the pipeline accepts S6:\n{dump}"),
    }
    // The oracle's refusal, byte for byte: exit status 1, and one
    // stderr line once the trace pokes are filtered.
    let (accepted, stderr) = oracle_verdict("s6_scope_exit_claim_read_refused.lua", S6);
    assert!(!accepted, "the oracle accepts S6: {stderr:?}");
    assert_eq!(stderr, [REFUSED.to_string()]);
}

#[test]
fn s8_arm_split_do_exit() {
    let (ast, facts) = common::facts_of(S8);
    let dump = alm::dump::render_shape(&facts, &ast);
    let Stmt::Do { body, .. } = &ast[0] else {
        panic!("the program is one do block")
    };
    let Stmt::If { .. } = &body[2] else {
        panic!("the block's third statement is the if")
    };
    let mix_base = site_of(&facts, initializer(&body[0]).id());
    // The If joins `mix` mixed — `{99}` on the then arm, the row
    // `mix_base[0]` on the else arm — so at the block's death
    // `plan_mixed` reads the arms back: the then arm owns a fresh
    // ctor and never defers; the else arm's row has its origin in
    // `mix_base`, still live, so it defers. One deferring arm and one
    // firing arm is the split: the free rides the join's tag, it is
    // `nothing_on` the then arm (the tag's false), and keeps nothing —
    // `mix_base` borrows none of the fresh ctor. The binding is pushed
    // housed and skipped: the block's own free is `mix_base`'s.
    assert_eq!(
        arm_do_exit_at(&dump, 1, 0),
        [ArmSplit {
            at: Some((1, 0)),
            carrier: "mix".into(),
            tag: "if @line 4".into(),
            nothing_on: false,
            keeps: Vec::new(),
        }]
    );
    assert_eq!(facts.arm_do_exit_frees.len(), 1);
    assert_eq!(
        do_exit_at(&dump, 1, 0),
        [Freed {
            site: mix_base,
            carrier: "mix_base".into(),
            keeps: Vec::new(),
        }]
    );
    // The If inside the block owns two arm scopes of its own. Each
    // assigns to `mix`, a binding of the block, so each dies owning
    // nothing: its key lands with an empty list.
    assert_eq!(
        facts.do_exit_frees.len(),
        3,
        "the block and the if's two arms — no other scope died"
    );
    for arm in [0, 1] {
        assert!(
            facts
                .do_exit_frees
                .get(&(body[2].id(), arm))
                .is_some_and(|frees| frees.is_empty()),
            "the if's arm {arm} frees nothing"
        );
    }
    assert!(root_exit(&dump).is_empty());
    assert!(facts.arm_root_exit_frees.is_empty());
    // The tag the split rides is the join's own fact.
    assert_eq!(section(&dump, "join-tags"), ["  @line 4 -> false"]);
    let oracle = oracle_exit_counts("s8_arm_split_do_exit.lua", S8);
    assert_eq!(
        (oracle.arm_split, oracle.do_exit, oracle.root_exit),
        (1, 1, 0)
    );
    let mine = count_exit_families(&facts);
    assert_eq!((mine.arm_split, mine.do_exit, mine.root_exit), (1, 1, 0));
    // The arm-split lists' one do-exit witness (`L7_PORT_MAP.md` §8):
    // the phi'd carrier freed by the arm map, on the join's edge.
    assert_ir_skeleton("s8_arm_split_do_exit.lua", S8);
}

#[test]
fn s9_arm_split_root() {
    let (ast, facts) = common::facts_of(S9);
    let dump = alm::dump::render_shape(&facts, &ast);
    let mix_base = site_of(&facts, initializer(&ast[0]).id());
    let Stmt::If { .. } = &ast[2] else {
        panic!("the program's third statement is the if")
    };
    // The same join at the root: the drain finds `mix` mixed and
    // splits it — `nothing_on` the then arm, keeping nothing — and
    // frees `mix_base` plainly.
    assert_eq!(
        arm_root(&dump),
        [ArmSplit {
            at: None,
            carrier: "mix".into(),
            tag: "if @line 3".into(),
            nothing_on: false,
            keeps: Vec::new(),
        }]
    );
    assert_eq!(facts.arm_root_exit_frees.len(), 1);
    assert_eq!(
        root_exit(&dump),
        [Freed {
            site: mix_base,
            carrier: "mix_base".into(),
            keeps: Vec::new(),
        }]
    );
    // The If's two arm scopes died owning nothing (as in S8): their
    // keys land with empty lists and print no line.
    assert_eq!(facts.do_exit_frees.len(), 2, "the if's two arms");
    for arm in [0, 1] {
        assert!(
            facts
                .do_exit_frees
                .get(&(ast[2].id(), arm))
                .is_some_and(|frees| frees.is_empty()),
            "the if's arm {arm} frees nothing"
        );
    }
    assert!(facts.arm_do_exit_frees.is_empty());
    assert_eq!(section(&dump, "join-tags"), ["  @line 3 -> false"]);
    let oracle = oracle_exit_counts("s9_arm_split_root.lua", S9);
    assert_eq!(
        (oracle.arm_split, oracle.do_exit, oracle.root_exit),
        (1, 1, 1)
    );
    let mine = count_exit_families(&facts);
    assert_eq!((mine.arm_split, mine.do_exit, mine.root_exit), (1, 1, 1));
    // The arm-split lists' one root-drain witness (`L7_PORT_MAP.md` §8).
    assert_ir_skeleton("s9_arm_split_root.lua", S9);
}

// — 6.3: the return and break edges (`L6_PORT_MAP.md` §7). The
// programs keep their own line numbers, as 6.2's do.

/// E2: a return at the root — no fn entry, the boundary.
const E2: &str = "local t = {1}
local u = {2}
return t
";

/// E4: a break inside a loop body that owns a ctor.
const E4: &str = "local i = 0
while i < 3 do
    local child = {i}
    if i == 1 then break end
    i = i + 1
end
";

/// E5: a table-typed return reading through a ctor base.
const E5: &str = "local g = function() return ({{1}})[0] end
local r = g()
print(r[0])
";

/// E6: a scalar return whose value reads a ctor.
const E6: &str = "local g = function() return ({4})[0] end
print(g())
";

/// E8: a fn literal declared by a `local`.
const E8: &str = "local f = function(c)
    local m = {3}
    print(m[0])
end
f(0)
";

/// E9: a fn literal assigned to a declared name.
const E9: &str = "local f
f = function()
    local m = {3}
    print(m[0])
end
f()
";

/// An edge entry — `  @line L site S carrier keeps: …` — as the
/// statement's line and the free.
fn edge_entry(line: &str) -> (u32, Freed) {
    let (head, keeps) = keeps_field(line);
    let (at, rest) = head
        .strip_prefix("@line ")
        .and_then(|rest| rest.split_once(" site "))
        .unwrap_or_else(|| panic!("not an edge entry: {line:?}"));
    let (site, carrier) = rest.split_once(' ').expect("the carrier");
    (
        at.parse().expect("a line number"),
        Freed {
            site: site.parse().expect("a site id"),
            carrier: carrier.to_string(),
            keeps,
        },
    )
}

/// The frees of one edge list — `ret-path-frees`,
/// `break-path-frees`, `ret-path-keep-frees` — keyed by the statement
/// at `line`: empty when that statement plans none there. The edge
/// planners never mint an empty list, so an unplanned edge prints no
/// line.
fn edge_at(dump: &str, list: &str, line: u32) -> Vec<Freed> {
    section(dump, list)
        .iter()
        .filter_map(|entry| edge_entry(entry).into())
        .filter(|(at, _)| *at == line)
        .map(|(_, f)| f)
        .collect()
}

/// A corpus case's text.
fn case(name: &str) -> String {
    std::fs::read_to_string(cases_dir().join(name))
        .unwrap_or_else(|e| panic!("{name} unreadable: {e}"))
}

#[test]
fn e1_return_path_frees() {
    // The corpus twin, and counts only — a nine-return program's
    // law-derived contents are not worth hand-deriving. Its plate
    // reads: one bare return that frees what it leaves behind, two
    // returns inside a fn that carry their reached binding to the
    // caller, and one scalar return that mints the stmt temp its value
    // reads (the entry 6.1 could not mint).
    let text = case("29_pin_return_path_frees.lua");
    let (_, facts) = common::facts_of(&text);
    let oracle = oracle_exit_counts("29_pin_return_path_frees.lua", &text);
    assert_eq!(
        (
            oracle.ret_path,
            oracle.ret_keep,
            oracle.stmt_temp,
            oracle.root_exit,
        ),
        (1, 3, 2, 1)
    );
    assert!(
        oracle.do_exit <= 3,
        "the oracle poked {} do-exit frees",
        oracle.do_exit
    );
    let mine = count_exit_families(&facts);
    assert_eq!(
        (mine.ret_path, mine.ret_keep, mine.stmt_temp, mine.root_exit,),
        (
            oracle.ret_path,
            oracle.ret_keep,
            oracle.stmt_temp,
            oracle.root_exit,
        ),
        "alm's four families against the oracle's pokes"
    );
    assert_eq!(mine.do_exit, 3, "two scope deaths and the root drain");
}

#[test]
fn e2_boundary_return() {
    let (ast, facts) = common::facts_of(E2);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A return with no fn entry is the boundary: the scopes from the
    // entry outward — the root scope alone — re-plan, and every keep
    // clears (the host owns the artifact's exit). The frees then split
    // by reach: `t`'s alias is what the return hands out, so `t`'s free
    // is a keep-free and `u`'s a plain free.
    assert!(
        matches!(&ast[2], Stmt::Return { .. }),
        "the program returns at its root"
    );
    assert_eq!(
        edge_at(&dump, "ret-path-frees", 3),
        [Freed {
            site: site_born_at(&dump, 2),
            carrier: "u".into(),
            keeps: Vec::new(),
        }]
    );
    assert_eq!(
        edge_at(&dump, "ret-path-keep-frees", 3),
        [Freed {
            site: site_born_at(&dump, 1),
            carrier: "t".into(),
            keeps: Vec::new(),
        }]
    );
    // A returned name reads through no ctor, so there is no base to
    // keep; and nothing else in the program returns or breaks.
    assert!(
        section(&dump, "ret-path-keep-temps").is_empty(),
        "a returned name has no ctor base:\n{}",
        dump
    );
    assert!(section(&dump, "break-path-frees").is_empty());
    assert_eq!(facts.ret_path_frees.len(), 1, "one key — the return's");
    assert_eq!(facts.ret_path_keep_frees.len(), 1, "one key — the return's");
    let oracle = oracle_exit_counts("e2_boundary_return.lua", E2);
    assert_eq!((oracle.ret_path, oracle.ret_keep), (1, 1));
    let mine = count_exit_families(&facts);
    assert_eq!((mine.ret_path, mine.ret_keep), (1, 1));
    assert_ir_skeleton("e2_boundary_return.lua", E2);
}

#[test]
fn e4_break_path() {
    let (ast, facts) = common::facts_of(E4);
    let dump = alm::dump::render_shape(&facts, &ast);
    // The break plans the scopes from the loop entry outward with the
    // plan's arm split off: the `if`'s then arm — a scope of its own,
    // owning nothing — and the loop body, where `child` was born. A
    // break hands nothing out, so there is no reach to split by: plain
    // frees only.
    //
    // (The port map's pre-flight text keyed this entry `@5`; the break
    // is the program's fourth line. The lines come off the statements
    // here, not off a hand count.)
    let Stmt::While { body, .. } = &ast[1] else {
        panic!("the program's second statement is the loop")
    };
    let Stmt::If { then_body, .. } = &body[1] else {
        panic!("the loop body's second statement is the test")
    };
    let [Stmt::Break { .. }] = then_body.as_slice() else {
        panic!("the then arm is the break alone")
    };
    let (born, at) = (body[0].loc().line, then_body[0].loc().line);
    assert_eq!(
        (born, at),
        (3, 4),
        "`child` is declared on line 3 and the break is line 4"
    );
    assert_eq!(
        edge_at(&dump, "break-path-frees", at),
        [Freed {
            site: site_born_at(&dump, born),
            carrier: "child".into(),
            keeps: Vec::new(),
        }]
    );
    assert_eq!(facts.break_path_frees.len(), 1, "one key — the break's");
    assert!(section(&dump, "ret-path-frees").is_empty());
    assert!(section(&dump, "ret-path-keep-frees").is_empty());
    assert!(section(&dump, "ret-path-keep-temps").is_empty());
    let oracle = oracle_exit_counts("e4_break_path.lua", E4);
    assert_eq!(oracle.ret_path, 1);
    let mine = count_exit_families(&facts);
    assert_eq!(mine.ret_path, 1);
    assert_ir_skeleton("e4_break_path.lua", E4);
}

#[test]
fn e4_twin_corpus_break_on_inclusive_limit() {
    // The corpus twin, under its own flags (base 1, inclusive limit)
    // and through the canonical path: the loop's `break` on line 13
    // leaves the loop body owning `child` — one break-path entry,
    // freeing a ctor born with `child` on line 12.
    const NAME: &str = "for_inclusive_base1_break_on_inclusive_limit.lua";
    let text = case(NAME);
    let dump = match analyze_with_lever(NAME.into(), text.clone(), true) {
        Ok(dump) => dump,
        Err((_stage, refusal)) => panic!("the pipeline refuses the case: {refusal}"),
    };
    let entries: Vec<(u32, Freed)> = section(&dump, "break-path-frees")
        .iter()
        .map(|line| edge_entry(line))
        .collect();
    assert_eq!(entries.len(), 1, "one break-path entry — the loop's break");
    let (at, freed) = &entries[0];
    assert_eq!(*at, 13, "keyed by the loop's break");
    assert_eq!(freed.carrier, "child");
    assert!(freed.keeps.is_empty());
    assert!(
        sites_born_at(&dump, 12).contains(&freed.site),
        "the break frees a ctor born with `child` on line 12: {}",
        freed.site
    );
    let oracle = oracle_exit_counts(NAME, &text);
    assert_eq!(oracle.ret_path, 1);
}

#[test]
fn e5_return_keep_temps_ctor_base() {
    let (ast, facts) = common::facts_of(E5);
    let dump = alm::dump::render_shape(&facts, &ast);
    let Stmt::LocalDecl { exprs, .. } = &ast[0] else {
        panic!("the program declares g")
    };
    let Expr::Function { body, .. } = &exprs[0] else {
        panic!("g is a function literal")
    };
    let [
        Stmt::Return {
            value: Some(value), ..
        },
    ] = body.as_slice()
    else {
        panic!("g's body is one return of a value")
    };
    let Expr::Index { obj, .. } = value else {
        panic!("the return reads through an index")
    };
    // A table-typed return keeps its value's ctor *bases*: the base of
    // `({{1}})[0]` is the outer ctor, the row's housing. It is a
    // keep-temp — not a temp the statement frees, since a Return
    // statement scans none — and the row `{1}` inside it is not listed
    // on its own.
    assert_eq!(
        temp_sites_at(&dump, "ret-path-keep-temps", 1),
        [site_of(&facts, obj.id())]
    );
    assert_eq!(facts.ret_path_keep_temps.len(), 1, "one key — the return's");
    assert!(
        section(&dump, "stmt-temp-frees").is_empty(),
        "the base is kept, not freed as a temp:\n{}",
        dump
    );
    let oracle = oracle_exit_counts("e5_return_keep_temps_ctor_base.lua", E5);
    assert_eq!(oracle.ret_keep, 1);
    let mine = count_exit_families(&facts);
    assert_eq!(mine.ret_keep, 1);
    assert_ir_skeleton("e5_return_keep_temps_ctor_base.lua", E5);
}

#[test]
fn e6_scalar_return_temps() {
    let (ast, facts) = common::facts_of(E6);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A scalar return keeps no bases; its temps are statement temps.
    // The value is collected with `Escapes`, and the Index arm hands
    // its obj `Dies` whatever fate it was given — so `{4}` is a temp,
    // keyed by the return statement itself, from `plan_return_exits`.
    assert!(matches!(&ast[0], Stmt::LocalDecl { .. }));
    assert_eq!(temp_lines(&dump, "stmt-temp-frees"), [1]);
    assert_eq!(
        temp_sites_at(&dump, "stmt-temp-frees", 1),
        [site_born_at(&dump, 1)]
    );
    assert!(section(&dump, "ret-path-keep-temps").is_empty());
    let oracle = oracle_exit_counts("e6_scalar_return_temps.lua", E6);
    assert_eq!(oracle.stmt_temp, 1);
    let mine = count_exit_families(&facts);
    assert_eq!(mine.stmt_temp, 1);
    assert_ir_skeleton("e6_scalar_return_temps.lua", E6);
}

#[test]
fn e8_fn_scope_exit_localdecl() {
    let (ast, facts) = common::facts_of(E8);
    let dump = alm::dump::render_shape(&facts, &ast);
    // A value statement mints k = 2 for its fn literal. At the body's
    // death the fn-body site plans the innermost scope after the body
    // walk: `m` dies there with its one ctor, nothing kept. Neither
    // control arm (k = 0, k = 1) is this literal's key.
    assert!(matches!(&ast[0], Stmt::LocalDecl { .. }));
    assert_eq!(
        do_exit_at(&dump, 1, 2),
        [Freed {
            site: site_born_at(&dump, 2),
            carrier: "m".into(),
            keeps: Vec::new(),
        }]
    );
    for arm in [0, 1] {
        assert!(
            do_exit_at(&dump, 1, arm).is_empty(),
            "arm {arm} is not the literal's key"
        );
    }
    assert_eq!(
        facts.do_exit_frees.len(),
        1,
        "one scope key — the fn body's"
    );
    assert!(facts.do_exit_frees.contains_key(&(ast[0].id(), 2)));
    assert_eq!(
        section(&dump, "fn-scope-keys"),
        ["  fn @line 1 -> (@line 1, arm 2)"]
    );
    let oracle = oracle_exit_counts("e8_fn_scope_exit_localdecl.lua", E8);
    assert_eq!(oracle.do_exit, 1);
    let mine = count_exit_families(&facts);
    assert_eq!(mine.do_exit, 1);
    assert_ir_skeleton("e8_fn_scope_exit_localdecl.lua", E8);
}

#[test]
fn e9_fn_scope_exit_assignment() {
    let (ast, facts) = common::facts_of(E9);
    let dump = alm::dump::render_shape(&facts, &ast);
    // E8's literal assigned to a declared name instead: an Assignment
    // mints the same k = 2, from the statement's own line.
    assert!(matches!(&ast[1], Stmt::Assignment { .. }));
    assert_eq!(
        do_exit_at(&dump, 2, 2),
        [Freed {
            site: site_born_at(&dump, 3),
            carrier: "m".into(),
            keeps: Vec::new(),
        }]
    );
    for arm in [0, 1] {
        assert!(
            do_exit_at(&dump, 2, arm).is_empty(),
            "arm {arm} is not the literal's key"
        );
    }
    assert_eq!(
        facts.do_exit_frees.len(),
        1,
        "one scope key — the fn body's"
    );
    assert!(facts.do_exit_frees.contains_key(&(ast[1].id(), 2)));
    assert_eq!(
        section(&dump, "fn-scope-keys"),
        ["  fn @line 2 -> (@line 2, arm 2)"]
    );
    let oracle = oracle_exit_counts("e9_fn_scope_exit_assignment.lua", E9);
    assert_eq!(oracle.do_exit, 1);
    let mine = count_exit_families(&facts);
    assert_eq!(mine.do_exit, 1);
    assert_ir_skeleton("e9_fn_scope_exit_assignment.lua", E9);
}

// — 7.3: the IR skeletons (`L7_PORT_MAP.md` §8). The facts above are
// the law's half; the skeleton is the lowerer's: alm's lowering of the
// pin's own source must project to the same canonical skeleton as the
// frozen oracle's fresh IR. Each row below was measured from
// `oracle_ir` and frozen only after a line-by-line reading confirmed
// every line against the pin's law — the arm frees, the keeps, the
// scope deaths, the ret and break edges the facts half asserts are the
// frees the skeleton shows.
//
// Three programs have no row: S6 never lowers (the checker refuses the
// read-after-death — the pin above IS the refusal, byte-exact); L1 is
// the lease (its oracle skeleton carries the bug — pinning it would
// pass the bug as green and double L6's one lease); and the two corpus
// twins are locked cases the corpus skeleton leg already owns.

/// The pin's IR half: alm's lowering, projected, must equal the frozen
/// oracle skeleton. The three-case failure detail is the corpus leg's,
/// in miniature.
fn assert_ir_skeleton(name: &str, text: &str) {
    let want = pin_skeleton(name);
    let program = match lowered(name.to_string(), text.to_string(), true) {
        Ok(program) => program,
        Err((stage, msg)) => panic!("{name}: the pin program refused at {stage:?}: {msg}"),
    };
    let got = ir_skeleton(&program);
    if got == want {
        return;
    }
    for (i, (a, b)) in got.lines.iter().zip(want.lines.iter()).enumerate() {
        if a != b {
            panic!("{name}: first differing skeleton line {i}:\n  alm   : {a}\n  oracle: {b}");
        }
    }
    if got.lines.len() != want.lines.len() {
        panic!(
            "{name}: skeleton line counts differ: alm {}, oracle {}",
            got.lines.len(),
            want.lines.len()
        );
    }
    panic!(
        "{name}: the skeleton lines are equal but the counters drift —\n  \
         alm   : (calls {}, brs {}, rets {}, phis {}) {:?}\n  \
         oracle: (calls {}, brs {}, rets {}, phis {}) {:?}",
        got.calls,
        got.brs,
        got.rets,
        got.phis,
        got.symbols,
        want.calls,
        want.brs,
        want.rets,
        want.phis,
        want.symbols,
    );
}

/// Builds the frozen skeleton: the counters and the symbol map are
/// derived from the lines the way the reader mints them — a line and
/// its count move together by construction.
fn skeleton_of(lines: &[&str]) -> common::Skeleton {
    let mut sk = common::Skeleton::default();
    for line in lines {
        let mut words = line.split_whitespace();
        match words.next() {
            Some("call") => {
                sk.calls += 1;
                let sym = words.next().expect("a call names its symbol");
                *sk.symbols
                    .entry(sym.trim_start_matches('@').to_string())
                    .or_default() += 1;
            }
            Some("br") => sk.brs += 1,
            Some("ret") => sk.rets += 1,
            Some("phi") => sk.phis += 1,
            other => panic!("not a canonical skeleton line: {other:?} in {line:?}"),
        }
        sk.lines.push(line.to_string());
    }
    // The datums: no pin program pools a string, and none crosses the
    // boundary — the oracle's fresh IR agrees for every row below.
    sk.strreg = None;
    sk.arg_kind = Some(alm::abi::ALM_ARG_NONE);
    sk
}

/// The frozen oracle skeletons, keyed by the pin's oracle name.
fn pin_skeleton(name: &str) -> common::Skeleton {
    let lines: &[&str] = match name {
        "t1_stmt_temp_index_base.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 1",
            "call @alm_tbl_set %v4 1 2",
            "br %b1",
            "phi %v10 %v4 %b0 null %b2",
            "call @alm_tbl_get %v2 %v10 0 8",
            "call @alm_print_int %v2",
            "call @alm_print_nl",
            "call @alm_tbl_free %v4",
            "call @alm_tbl_new %v13 8 0",
            "call @alm_tbl_set %v13 0 3",
            "call @alm_tbl_set %v13 1 4",
            "call @alm_tbl_get %v12 %v13 0 8",
            "call @alm_print_int %v12",
            "call @alm_print_nl",
            "call @alm_tbl_free %v13",
            "call @alm_tbl_new %v21 8 0",
            "call @alm_tbl_set %v21 0 9",
            "call @alm_tbl_set %v21 1 8",
            "call @alm_tbl_get %v26 %v21 0 8",
            "call @alm_print_int %v26",
            "call @alm_print_nl",
            "call @alm_tbl_free %v21",
            "ret null",
            "br %b1",
        ],
        "t2_ctor_escapes_into_binding.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v1 8 0",
            "call @alm_tbl_set %v1 0 1",
            "call @alm_tbl_set %v1 1 2",
            "call @alm_tbl_new %v6 8 0",
            "call @alm_tbl_set %v6 0 3",
            "call @alm_tbl_new %v9 8 0",
            "call @alm_tbl_set %v9 0 4",
            "call @alm_tbl_free %v1",
            "call @alm_tbl_get %v13 %v9 0 8",
            "call @alm_tbl_get %v16 %v6 0 8",
            "call @alm_print_int %v12",
            "call @alm_print_nl",
            "call @alm_tbl_free %v9",
            "call @alm_tbl_free %v6",
            "ret null",
        ],
        "t3_index_base_scans_as_dies.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_get %v1 %v2 0 8",
            "call @alm_tbl_free %v2",
            "call @alm_print_int %v1",
            "call @alm_print_nl",
            "ret null",
        ],
        "t4_len_and_binary_operands.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 10",
            "call @alm_tbl_set %v2 1 20",
            "call @alm_tbl_len %v1 %v2",
            "call @alm_print_int %v1",
            "call @alm_print_nl",
            "call @alm_tbl_free %v2",
            "call @alm_tbl_new %v7 1 12",
            "call @alm_tbl_new %v10 1 12",
            "call @alm_print_bool %v8",
            "call @alm_print_nl",
            "call @alm_tbl_free %v10",
            "call @alm_tbl_free %v7",
            "ret null",
        ],
        "t5_call_arg_fates.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 9",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_new %v6 8 138",
            "call @alm_tbl_set_row %v6 0 %v1",
            "call @alm_tbl_new %v10 8 0",
            "call @alm_tbl_set %v10 0 7",
            "call @alm_tbl_set %v10 1 8",
            "call @alm_tbl_get %v17 %v6 0 8",
            "call @alm_tbl_set_row %v17 1 %v10",
            "call @alm_tbl_new %v23 8 0",
            "call @alm_tbl_set %v23 0 5",
            "br %b1",
            "phi %v28 %v23 %b0 null %b2",
            "call @alm_tbl_free %v23",
            "call @alm_tbl_new %v31 8 0",
            "call @alm_tbl_set %v31 9 1",
            "call @alm_tbl_free %v31",
            "call @alm_tbl_free %v6",
            "ret null",
            "br %b1",
        ],
        "t6_and_or_arm_law.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 1",
            "call @alm_tbl_get %v3 %v4 0 8",
            "call @alm_tbl_free %v4",
            "br %v2 %b1 %b2",
            "call @alm_tbl_new %v11 8 0",
            "call @alm_tbl_set %v11 0 2",
            "call @alm_tbl_get %v10 %v11 0 8",
            "call @alm_tbl_free %v11",
            "br %b3",
            "br %b3",
            "phi %v1 %v9 %b1 0 %b2",
            "call @alm_print_bool %v1",
            "call @alm_print_nl",
            "call @alm_tbl_new %v20 8 0",
            "call @alm_tbl_set %v20 0 1",
            "call @alm_tbl_get %v19 %v20 0 8",
            "call @alm_tbl_free %v20",
            "br %v18 %b4 %b5",
            "br %b6",
            "call @alm_tbl_new %v27 8 0",
            "call @alm_tbl_set %v27 0 2",
            "call @alm_tbl_get %v26 %v27 0 8",
            "call @alm_tbl_free %v27",
            "br %b6",
            "phi %v17 1 %b4 %v25 %b5",
            "call @alm_print_bool %v17",
            "call @alm_print_nl",
            "ret null",
        ],
        "t7_cond_temps.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v3 8 0",
            "call @alm_tbl_set %v3 0 1",
            "call @alm_tbl_get %v2 %v3 0 8",
            "call @alm_tbl_free %v3",
            "br %v1 %b1 %b2",
            "call @alm_print_int 9",
            "call @alm_print_nl",
            "br %b3",
            "br %b3",
            "br %b4",
            "phi %v10 0 %b3 %v18 %b5",
            "call @alm_tbl_new %v13 8 0",
            "call @alm_tbl_set %v13 0 5",
            "call @alm_tbl_get %v12 %v13 %v10 8",
            "call @alm_tbl_free %v13",
            "br %v11 %b5 %b6",
            "br %b4",
            "ret null",
        ],
        "t8_fn_bodies_replan_recursively.lua" => &["br %b0", "ret null"],
        "t9_deepfree_pruning.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v3 8 0",
            "call @alm_tbl_set %v3 0 1",
            "call @alm_tbl_new %v2 8 138",
            "call @alm_tbl_set_row %v2 0 %v3",
            "call @alm_tbl_new %v8 8 0",
            "call @alm_tbl_set %v8 0 2",
            "call @alm_tbl_new %v7 8 138",
            "call @alm_tbl_set_row %v7 0 %v8",
            "call @alm_print_bool %v1",
            "call @alm_print_nl",
            "call @alm_tbl_free %v7",
            "call @alm_tbl_free %v2",
            "ret null",
        ],
        "l1_control_arm_temp_under_record_ctor.lua" => &[
            "br %b0",
            "br %v3 %b1 %b2",
            "call @alm_tbl_new %v8 8 0",
            "call @alm_tbl_set %v8 0 1",
            "call @alm_tbl_get %v7 %v8 0 8",
            "call @alm_tbl_free %v8",
            "br %b3",
            "br %b3",
            "phi %v2 %v6 %b1 0 %b2",
            "call @alm_tbl_new %v1 1 4",
            "call @alm_tbl_set_skey %v1 -5808549176572512143 %v2",
            "call @alm_tbl_get_skey %v16 %v1 -5808549176572512143 1",
            "call @alm_print_bool %v16",
            "call @alm_print_nl",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "s1_do_plain_free.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v1 8 0",
            "call @alm_tbl_set %v1 0 1",
            "call @alm_tbl_get %v5 %v1 0 8",
            "call @alm_print_int %v5",
            "call @alm_print_nl",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "s2_while_body_scope_free.lua" => &[
            "br %b0",
            "br %b1",
            "phi %v2 0 %b0 %v13 %b2",
            "br %v3 %b2 %b3",
            "call @alm_tbl_new %v6 8 0",
            "call @alm_tbl_set %v6 0 %v2",
            "call @alm_tbl_get %v10 %v6 0 8",
            "call @alm_print_int %v10",
            "call @alm_print_nl",
            "call @alm_tbl_free %v6",
            "br %b1",
            "ret null",
        ],
        "s3_if_arm_scope_free.lua" => &[
            "br %b0",
            "br %v1 %b1 %b2",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 1",
            "call @alm_tbl_get %v8 %v4 0 8",
            "call @alm_print_int %v8",
            "call @alm_print_nl",
            "call @alm_tbl_free %v4",
            "br %b3",
            "br %b3",
            "ret null",
        ],
        "s4_root_drain.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v1 8 0",
            "call @alm_tbl_set %v1 0 5",
            "call @alm_tbl_set %v1 1 6",
            "call @alm_tbl_new %v6 8 0",
            "call @alm_tbl_set %v6 0 7",
            "call @alm_tbl_get %v10 %v1 0 8",
            "call @alm_tbl_get %v13 %v6 0 8",
            "call @alm_print_int %v9",
            "call @alm_print_nl",
            "call @alm_tbl_free %v6",
            "call @alm_tbl_free %v1",
            "ret null",
        ],
        "s5_housed_origin_defers_fire_with_keeps.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 1",
            "call @alm_tbl_set %v2 1 2",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 3",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "call @alm_tbl_new %v12 8 138",
            "call @alm_tbl_get %v15 %v1 0 8",
            "call @alm_tbl_set_row %v12 0 %v15",
            "call @alm_tbl_get %v19 %v12 0 8",
            "call @alm_tbl_get %v18 %v19 0 8",
            "call @alm_print_int %v18",
            "call @alm_print_nl",
            "call @alm_tbl_free %v12",
            "call @alm_tbl_free_except %v1 %v15",
            "ret null",
        ],
        "s8_arm_split_do_exit.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 9",
            "call @alm_tbl_set %v2 1 8",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 7",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "br %v13 %b1 %b2",
            "call @alm_tbl_new %v16 8 0",
            "call @alm_tbl_set %v16 0 99",
            "br %b3",
            "call @alm_tbl_get %v20 %v1 0 8",
            "br %b3",
            "phi %v24 1 %b1 0 %b2",
            "phi %v25 %v16 %b1 %v20 %b2",
            "call @alm_tbl_get %v26 %v25 0 8",
            "call @alm_print_int %v26",
            "call @alm_print_nl",
            "call @alm_tbl_free %v1",
            "br %v30 %b4 %b5",
            "br %b6",
            "call @alm_tbl_free %v25",
            "br %b6",
            "ret null",
        ],
        "s9_arm_split_root.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v2 8 0",
            "call @alm_tbl_set %v2 0 9",
            "call @alm_tbl_set %v2 1 8",
            "call @alm_tbl_new %v7 8 0",
            "call @alm_tbl_set %v7 0 7",
            "call @alm_tbl_new %v1 8 138",
            "call @alm_tbl_set_row %v1 0 %v2",
            "call @alm_tbl_set_row %v1 1 %v7",
            "br %v13 %b1 %b2",
            "call @alm_tbl_new %v16 8 0",
            "call @alm_tbl_set %v16 0 99",
            "br %b3",
            "call @alm_tbl_get %v20 %v1 0 8",
            "br %b3",
            "phi %v24 1 %b1 0 %b2",
            "phi %v25 %v16 %b1 %v20 %b2",
            "call @alm_tbl_get %v26 %v25 0 8",
            "call @alm_print_int %v26",
            "call @alm_print_nl",
            "call @alm_tbl_free %v1",
            "br %v30 %b4 %b5",
            "br %b6",
            "call @alm_tbl_free %v25",
            "br %b6",
            "ret null",
        ],
        "e2_boundary_return.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v1 8 0",
            "call @alm_tbl_set %v1 0 1",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 2",
            "call @alm_tbl_free %v4",
            "br %b1",
            "phi %v9 %v1 %b0 null %b2",
            "ret %v9",
            "call @alm_tbl_free %v4",
            "call @alm_tbl_free %v1",
            "br %b1",
        ],
        "e4_break_path.lua" => &[
            "br %b0",
            "br %b1",
            "phi %v2 0 %b0 %v12 %b6",
            "br %v3 %b2 %b3",
            "call @alm_tbl_new %v6 8 0",
            "call @alm_tbl_set %v6 0 %v2",
            "br %v9 %b4 %b5",
            "phi %v15 %v2 %b1 %v2 %b4",
            "ret null",
            "call @alm_tbl_free %v6",
            "br %b3",
            "br %b6",
            "call @alm_tbl_free %v6",
            "br %b1",
            "br %b6",
        ],
        "e5_return_keep_temps_ctor_base.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v5 8 0",
            "call @alm_tbl_set %v5 0 1",
            "call @alm_tbl_new %v4 8 138",
            "call @alm_tbl_set_row %v4 0 %v5",
            "call @alm_tbl_get %v3 %v4 0 8",
            "call @alm_tbl_free_except %v4 %v3",
            "br %b1",
            "phi %v11 %v3 %b0 null %b2",
            "call @alm_tbl_get %v12 %v11 0 8",
            "call @alm_print_int %v12",
            "call @alm_print_nl",
            "ret null",
            "br %b1",
        ],
        "e6_scalar_return_temps.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 4",
            "call @alm_tbl_get %v3 %v4 0 8",
            "call @alm_tbl_free %v4",
            "br %b1",
            "phi %v9 %v3 %b0 0 %b2",
            "call @alm_print_int %v9",
            "call @alm_print_nl",
            "ret null",
            "br %b1",
        ],
        "e8_fn_scope_exit_localdecl.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 3",
            "call @alm_tbl_get %v7 %v4 0 8",
            "call @alm_print_int %v7",
            "call @alm_print_nl",
            "call @alm_tbl_free %v4",
            "ret null",
        ],
        "e9_fn_scope_exit_assignment.lua" => &[
            "br %b0",
            "call @alm_tbl_new %v4 8 0",
            "call @alm_tbl_set %v4 0 3",
            "call @alm_tbl_get %v7 %v4 0 8",
            "call @alm_print_int %v7",
            "call @alm_print_nl",
            "call @alm_tbl_free %v4",
            "ret null",
        ],
        other => panic!("no frozen IR skeleton for {other}"),
    };
    skeleton_of(lines)
}
