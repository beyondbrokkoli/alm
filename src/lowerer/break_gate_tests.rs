use crate::ast::{Expr, Loc, NodeId, Stmt, has_break, has_early_exit};

fn at() -> Loc {
    Loc { line: 1, col: 1 }
}

fn assign_i() -> Stmt {
    Stmt::Assignment {
        name: "i".to_string(),
        expr: Expr::Integer {
            value: 1,
            id: NodeId::mint(),
        },
        loc: at(),
        id: NodeId::mint(),
    }
}

#[test]
fn flat_break_is_this_loops() {
    assert!(has_break(&[Stmt::Break {
        loc: at(),
        id: NodeId::mint()
    }]));
    assert!(!has_break(&[assign_i()]));
}

#[test]
fn break_through_do_and_if_counts() {
    let cond = Expr::Boolean {
        value: true,
        id: NodeId::mint(),
    };
    let brk = vec![Stmt::Break {
        loc: at(),
        id: NodeId::mint(),
    }];
    assert!(has_break(&[Stmt::Do {
        body: brk.clone(),
        loc: at(),
        id: NodeId::mint()
    }]));
    assert!(has_break(&[Stmt::If {
        condition: cond.clone(),
        then_body: brk.clone(),
        else_body: vec![],
        loc: at(),
        id: NodeId::mint()
    }]));
    assert!(has_break(&[Stmt::If {
        condition: cond,
        then_body: vec![],
        else_body: brk,
        loc: at(),
        id: NodeId::mint()
    }]));
}

#[test]
fn break_inside_nested_while_binds_to_the_inner_loop() {
    let nested = vec![Stmt::While {
        condition: Expr::Boolean {
            value: true,
            id: NodeId::mint(),
        },
        body: vec![Stmt::Break {
            loc: at(),
            id: NodeId::mint(),
        }],
        loc: at(),
        id: NodeId::mint(),
    }];
    assert!(!has_break(&nested));
}

#[test]
fn break_inside_a_function_body_is_not_this_loops() {
    let fn_with_break = Stmt::LocalDecl {
        names: vec!["f".to_string()],
        exprs: vec![Expr::Function {
            params: vec![],
            body: vec![Stmt::Break {
                loc: at(),
                id: NodeId::mint(),
            }],
            id: NodeId::mint(),
        }],
        loc: at(),
        id: NodeId::mint(),
    };
    assert!(!has_break(&[fn_with_break]));

    let fn_with_own_loop = Stmt::LocalDecl {
        names: vec!["f".to_string()],
        exprs: vec![Expr::Function {
            params: vec![],
            body: vec![Stmt::While {
                condition: Expr::Boolean {
                    value: true,
                    id: NodeId::mint(),
                },
                body: vec![Stmt::Break {
                    loc: at(),
                    id: NodeId::mint(),
                }],
                loc: at(),
                id: NodeId::mint(),
            }],
            id: NodeId::mint(),
        }],
        loc: at(),
        id: NodeId::mint(),
    };
    assert!(!has_break(&[fn_with_own_loop]));
}

#[test]
fn early_exit_catches_return_at_any_loop_depth_and_stops_at_fn() {
    let ret = vec![Stmt::Return {
        value: None,
        loc: at(),
        id: NodeId::mint(),
    }];
    let cond = Expr::Boolean {
        value: true,
        id: NodeId::mint(),
    };
    assert!(has_early_exit(&ret));
    assert!(!has_early_exit(&[assign_i()]));
    assert!(has_early_exit(&[Stmt::Do {
        body: ret.clone(),
        loc: at(),
        id: NodeId::mint(),
    }]));
    assert!(has_early_exit(&[Stmt::If {
        condition: cond.clone(),
        then_body: ret.clone(),
        else_body: vec![],
        loc: at(),
        id: NodeId::mint(),
    }]));
    // A return inside a nested while still exits the enclosing function.
    assert!(has_early_exit(&[Stmt::While {
        condition: cond.clone(),
        body: ret.clone(),
        loc: at(),
        id: NodeId::mint(),
    }]));
    // A break at loop_depth == 0 counts, including after a nested while
    // (pinning that loop_depth decrements on exit from the inner loop).
    assert!(has_early_exit(&[Stmt::Break {
        loc: at(),
        id: NodeId::mint(),
    }]));
    assert!(has_early_exit(&[
        Stmt::While {
            condition: cond.clone(),
            body: vec![assign_i()],
            loc: at(),
            id: NodeId::mint(),
        },
        Stmt::Break {
            loc: at(),
            id: NodeId::mint(),
        },
    ]));
    // A break inside a nested while still binds to the inner loop, not the outer one.
    assert!(!has_early_exit(&[Stmt::While {
        condition: cond,
        body: vec![Stmt::Break {
            loc: at(),
            id: NodeId::mint(),
        }],
        loc: at(),
        id: NodeId::mint(),
    }]));
    // A nested function owns its own returns.
    let fn_with_ret = Stmt::LocalDecl {
        names: vec!["f".to_string()],
        exprs: vec![Expr::Function {
            params: vec![],
            body: ret,
            id: NodeId::mint(),
        }],
        loc: at(),
        id: NodeId::mint(),
    };
    assert!(!has_early_exit(&[fn_with_ret]));
}
