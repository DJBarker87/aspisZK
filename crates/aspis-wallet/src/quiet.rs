//! Status: target not yet established. HW-SPEC Q1 process entry boundary.
/// Install the process-global silent panic hook once, at binary entry, before
/// any proving or worker thread starts. Keep it for the entire process lifetime.
/// Do not replace it, chain a logging hook, or enable panic crash reporters.
/// The library prover must not install process-global hooks (HW-SPEC Q1).
/// This suppresses Rust panic-hook output; it does not suppress arbitrary I/O,
/// OS crash reporting, or hooks installed later by other application code.
pub fn install_silent_panic_hook() {
    std::panic::set_hook(Box::new(|_| {}));
}
