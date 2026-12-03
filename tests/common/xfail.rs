//! The lease helper.

/// The lease helper. A known defect is never
/// a passing pin of the buggy behaviour: `body` asserts the *correct*
/// behaviour and is expected to fail. A pass fails the run and names
/// the lease (`known_lease/<name>`, a namespace of its own) — a
/// passing `cargo test` is the only signal the next session acts on.
/// The analysis runs outside the body, so its panic is an ordinary
/// failure; the default panic hook is silenced only around the
/// expected one.
pub fn xfail(lease: &str, body: impl FnOnce() + std::panic::UnwindSafe) {
    let prev_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let failed = std::panic::catch_unwind(body).is_err();
    std::panic::set_hook(prev_hook);
    assert!(
        failed,
        "lease known_lease/{lease} passed — the defect is fixed: retire the \
         lease, add the corpus case that pins the fixed law, re-bless"
    );
}
