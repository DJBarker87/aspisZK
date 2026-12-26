
// Inserted only by --bench. Compare with the unwrapped pinned driver on native.
pub fn check_fixed_master(
    public: &PairForestTerminalStatement24, trace: &Trace24,
    sweep: Option<wallet_driver::Sweep>,
) -> Vec<u8> {
    let master = [42u8; 32];
    // Replace just the first commitment callback to exercise otherwise
    // rare exits. Count reservations even on the final rejected attempt.
    let seen = std::rc::Rc::new(core::cell::Cell::new(0u8));
    for (kind, expected, count) in [
        (Error::Rejected, Error::AttemptsExhausted, 8),
        (Error::Transcript, Error::Transcript, 1),
        (Error::Entropy, Error::Entropy, 1),
    ] {
        seen.set(0);
        let counter = seen.clone();
        let check = move |_: &[u8;32], seed: &[u8;32]| {
            let i = counter.get();
            assert!(i < 8);
            assert_eq!(*seed, if i == 0 { master } else {
                Host.digest(&[b"UNPROVED:V2:F5W24:RETRY", &master, &[i]])
            });
            counter.set(i+1);
            kind != Error::Entropy
        };
        let stub: wallet_driver::Sweep = match kind {
            Error::Rejected => |_,_,_| Err(Error::Rejected),
            Error::Transcript => |_,_,_| Err(Error::Transcript),
            _ => |_,_,_| panic!("attempt after duplicate"),
        };
        let error = wallet_driver::run(public, trace, Variant::S2, &master,
            Box::new(check), Some(stub)).unwrap_err();
        assert_eq!(error,expected);
        assert_eq!(seen.get(),count);
    }
    let mut i = 0u8;
    let reserve = move |_: &[u8;32], seed: &[u8;32]| {
        let expected = if i == 0 { master } else {
            Host.digest(&[b"UNPROVED:V2:F5W24:RETRY", &master, &[i]])
        };
        assert_eq!(seed, &expected);
        i += 1;
        true
    };
    let result = wallet_driver::run(public, trace, Variant::S2, &master, Box::new(reserve), sweep).unwrap();
    #[cfg(not(target_arch="wasm32"))]
    assert_eq!(result, prove_f5w24_with_master_seed(public, trace, Variant::S2, &master).unwrap());
    result.0
}
