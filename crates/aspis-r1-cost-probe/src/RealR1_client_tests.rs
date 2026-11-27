use super::*;
use alloc::vec::Vec;
use aspis_core::digest::LegacyHashFn;
use aspis_prover::{r0_fixture, HOST_HASH};

fn fixture(withdrawal: bool, direct: bool) {
    let fixture = r0_fixture::prepare(withdrawal);
    let mut id = [0u8; 16];
    getrandom::fill(&mut id).unwrap();
    let directory = std::env::temp_dir().join(alloc::format!("RealR1-client-{id:02x?}"));
    let mut ledger = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
    // Public addresses only: no account keys or funded accounts are created.
    let mut addresses = Vec::new();
    let started = std::time::Instant::now();
    let next_key = |k| {
        assert_eq!(k, addresses.len());
        let mut address = [0u8; 32];
        getrandom::fill(&mut address).unwrap();
        addresses.push(address);
        address
    };
    let result = if direct {
        let mut next_key = next_key;
        prover::prove_masked_retrying_with(fixture.public(), &fixture.compiled, Variant::S2, HOST_HASH, &mut ledger, |k| {
            StateOnlyAttemptSecrets::generate_for_mask_nonce(next_key(k)).map_err(|_| Error::Entropy)
        })
    } else {
        prove_for_proof_accounts(fixture.public(), &fixture.compiled, HOST_HASH, &mut ledger, next_key)
    }.expect("selected caller accepts within cap");
    std::println!("RealR1_CLIENT withdrawal={withdrawal} direct={direct} seconds={} attempts={}", started.elapsed().as_secs_f64(), result.attempts);
    assert_eq!(addresses.len(), result.attempts);
    assert!((1..=prover::ATTEMPT_CAP).contains(&result.attempts));
    let mut reserved = Vec::new();
    for entry in std::fs::read_dir(&directory).unwrap() {
        let record = std::fs::read(entry.unwrap().path()).unwrap();
        assert_eq!(&record[..16], b"ASPIS-MASK-V1\0\0\0");
        assert_eq!(record.len(), 80);
        reserved.push(<[u8; 32]>::try_from(&record[48..80]).unwrap());
    }
    assert_eq!(reserved.len(), addresses.len());
    assert!(addresses.iter().all(|a| reserved.contains(a)));
    let bytes = aspis_statement::pool_v1::encode_pool_v1_pair_forest_terminal_statement_v1(&fixture.statement).unwrap();
    let checkpoint = crate::verifier::tx1(fixture.public(), &bytes, &result.proof,
        crate::verifier::SPLIT, LegacyHashFn(HOST_HASH), None).unwrap();
    crate::verifier::tx2(&bytes, &result.proof, &checkpoint, LegacyHashFn(HOST_HASH), None).unwrap();
    crate::verifier::tx2_authenticated(&bytes, &result.proof, &checkpoint, LegacyHashFn(HOST_HASH), None).unwrap();
    crate::dense::verify(fixture.public(), &result.proof, HOST_HASH).unwrap();
    let repeated = prove_for_proof_accounts(fixture.public(), &fixture.compiled, HOST_HASH, &mut ledger, |_| addresses[result.attempts - 1]);
    assert!(matches!(repeated, Err(Error::Semantic)));
    assert_eq!(std::fs::read_dir(&directory).unwrap().count(), addresses.len());
    // Keep the reservation ledger: deleting it would enable nonce reuse.
    std::println!("RealR1_CLIENT retained_ledger={}", directory.display());
}

/// pv-aspis-rw: the first-order entry reserves exactly the nonces of the
/// attempts it entered, in order, publishes a verifying proof, records one
/// check per attempt, and fails closed on a second call with the same keys.
fn nonce_array(withdrawal: bool) {
    let fixture = r0_fixture::prepare(withdrawal);
    let mut id = [0u8; 16];
    getrandom::fill(&mut id).unwrap();
    let directory = std::env::temp_dir().join(alloc::format!("RealR1-client-nonces-{id:02x?}"));
    let mut ledger = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
    let mut nonces = [[0u8; 32]; prover::ATTEMPT_CAP];
    for nonce in nonces.iter_mut() {
        getrandom::fill(nonce).unwrap();
    }
    let _ = prover::take_check_times();
    let result = prove_for_proof_account_nonces(fixture.public(), &fixture.compiled, HOST_HASH, &mut ledger, &nonces)
        .expect("accepts within cap");
    assert_eq!(prover::take_check_times().len(), result.attempts);
    assert!((1..=prover::ATTEMPT_CAP).contains(&result.attempts));
    let mut reserved = Vec::new();
    for entry in std::fs::read_dir(&directory).unwrap() {
        let record = std::fs::read(entry.unwrap().path()).unwrap();
        assert_eq!(&record[..16], b"ASPIS-MASK-V1\0\0\0");
        assert_eq!(record.len(), 80);
        reserved.push(<[u8; 32]>::try_from(&record[48..80]).unwrap());
    }
    // Only the entered attempts reserved a nonce, and each reserved its own.
    assert_eq!(reserved.len(), result.attempts);
    assert!(nonces[..result.attempts].iter().all(|n| reserved.contains(n)));
    assert!(nonces[result.attempts..].iter().all(|n| !reserved.contains(n)));
    let bytes = aspis_statement::pool_v1::encode_pool_v1_pair_forest_terminal_statement_v1(&fixture.statement).unwrap();
    let checkpoint = crate::verifier::tx1(fixture.public(), &bytes, &result.proof,
        crate::verifier::SPLIT, LegacyHashFn(HOST_HASH), None).unwrap();
    crate::verifier::tx2(&bytes, &result.proof, &checkpoint, LegacyHashFn(HOST_HASH), None).unwrap();
    crate::dense::verify(fixture.public(), &result.proof, HOST_HASH).unwrap();
    // The explicit log of the `_timed` form carries the same count and leaves
    // the thread's store untouched.
    let mut fresh = [[0u8; 32]; prover::ATTEMPT_CAP];
    for nonce in fresh.iter_mut() {
        getrandom::fill(nonce).unwrap();
    }
    let mut log = prover::CheckTimesLog::default();
    let timed = prove_for_proof_account_nonces_timed(fixture.public(), &fixture.compiled, HOST_HASH, &mut ledger, &fresh, &mut log)
        .expect("accepts within cap");
    assert_eq!(log.len(), timed.attempts);
    assert_eq!(prover::take_check_times().len(), 0);
    // Same keys again: the first attempt's reservation is refused.
    let repeated = prove_for_proof_account_nonces(fixture.public(), &fixture.compiled, HOST_HASH, &mut ledger, &nonces);
    assert!(matches!(repeated, Err(Error::Semantic)));
    assert_eq!(std::fs::read_dir(&directory).unwrap().count(), result.attempts + timed.attempts);
    std::println!("RealR1_CLIENT nonces retained_ledger={}", directory.display());
}

#[test]
fn nonce_array_transfer() { nonce_array(false); }

#[test]
fn nonce_array_withdrawal() { nonce_array(true); }

#[test]
fn transfer() { fixture(false, false); }

#[test]
fn withdrawal() { fixture(true, false); }

/// Explicit contemporaneous performance control for the D168 wall-time gate.
#[test]
fn direct_baseline_transfer() { fixture(false, true); }

#[test]
fn direct_baseline_withdrawal() { fixture(true, true); }

// ---------------------------------------------------------------------------
// pv-r3a: `prove_for_proof_accounts` with the named provider `ProofAccountAttemptSecrets` against its body
// at 4e8dec876c7 (a closure around the caller's callback handed to `prove_masked_retrying_with`), kept
// verbatim. The two private seeds come from the OS in both, so proof bytes are not compared. Compared: the
// result (attempt count, audit, proof length, or the error); the calls the caller's callback sees (attempt
// number, and how many reservations the ledger holds at that moment); the nonces of the entered attempts in
// order; the reservations left in the ledger; and when the callback is dropped relative to the hand-over of
// the check times.

fn prove_for_proof_accounts_pinned(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    hash: HashFn,
    nonce_store: &mut DurableStateOnlyMaskNonceStore,
    mut proof_account: impl FnMut(usize) -> [u8; 32],
) -> Result<RetriedProof, Error> {
    prover::prove_masked_retrying_with(public, compiled, Variant::S2, hash, nonce_store, |k| {
        StateOnlyAttemptSecrets::generate_for_mask_nonce(proof_account(k)).map_err(|_| Error::Entropy)
    })
}

/// Dropped with the callback that owns it: records how many check times this thread's store holds then.
struct DropProbe<'a>(&'a core::cell::Cell<Option<usize>>);
impl Drop for DropProbe<'_> {
    fn drop(&mut self) {
        self.0.set(Some(prover::take_check_times().len()));
    }
}

type AccountsShape = (
    Result<(usize, prover::MaskedFixtureAudit, usize), Error>,
    Vec<(usize, usize)>,
    Vec<[u8; 32]>,
    Vec<[u8; 32]>,
    Option<usize>,
);

fn accounts_shape(fixture: &r0_fixture::Fixture, form: u8, keys: &[[u8; 32]; prover::ATTEMPT_CAP], verdicts: Option<&[bool]>) -> AccountsShape {
    let mut id = [0u8; 16];
    getrandom::fill(&mut id).unwrap();
    let directory = std::env::temp_dir().join(alloc::format!("RealR1-client-r3a-{id:02x?}"));
    let mut ledger = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
    prover::test_hooks::clear();
    if let Some(verdicts) = verdicts {
        prover::test_hooks::force(verdicts);
    }
    let _ = prover::take_check_times();
    let calls = core::cell::RefCell::new(Vec::new());
    let at_drop = core::cell::Cell::new(None);
    let probe = DropProbe(&at_drop);
    let (calls_seen, ledger_directory) = (&calls, &directory);
    // `move`: the callback owns the probe, so the probe is dropped where the callback is.
    let callback = move |k: usize| {
        let _ = &probe;
        calls_seen.borrow_mut().push((k, std::fs::read_dir(ledger_directory).unwrap().count()));
        keys[k]
    };
    // 0: the entry with the pointer; 1: its base body; 2: the pointer-free entry `prove_for_proof_accounts_sha256`.
    let out = match form {
        0 => prove_for_proof_accounts(fixture.public(), &fixture.compiled, HOST_HASH, &mut ledger, callback),
        1 => prove_for_proof_accounts_pinned(fixture.public(), &fixture.compiled, HOST_HASH, &mut ledger, callback),
        _ => prove_for_proof_accounts_sha256(fixture.public(), &fixture.compiled, &mut ledger, callback),
    };
    let entered: Vec<[u8; 32]> = prover::test_hooks::attempts().iter().map(|a| a.mask_nonce).collect();
    prover::test_hooks::clear();
    // The callback took the check times when it was dropped; nothing is left for a later reader.
    assert_eq!(prover::take_check_times().len(), 0);
    drop(ledger);
    let mut reserved = Vec::new();
    for entry in std::fs::read_dir(&directory).unwrap() {
        let record = std::fs::read(entry.unwrap().path()).unwrap();
        reserved.push(<[u8; 32]>::try_from(&record[48..80]).unwrap());
    }
    reserved.sort();
    let _ = std::fs::remove_dir_all(&directory);
    (out.map(|found| (found.attempts, found.audit, found.proof.len())), calls.into_inner(), entered, reserved, at_drop.get())
}

#[test]
fn pv_r3a_prove_for_proof_accounts_matches_pinned() {
    let fixture = r0_fixture::prepare(false);
    let distinct: [[u8; 32]; prover::ATTEMPT_CAP] = core::array::from_fn(|k| core::array::from_fn(|i| (17 * k + i + 1) as u8));
    let mut zero_second = distinct;
    zero_second[1] = [0; 32];
    let mut repeated_second = distinct;
    repeated_second[1] = distinct[0];
    // (keys, forced verdicts, calls of the callback, reservations, expected result kind)
    let cases: [(&[[u8; 32]; prover::ATTEMPT_CAP], &[bool], usize, usize, Option<Error>); 5] = [
        (&distinct, &[true], 1, 1, None),
        (&distinct, &[false, false, true], 3, 3, None),
        (&distinct, &[false; 9], 8, 8, Some(Error::AttemptsExhausted)),
        (&zero_second, &[false, true], 2, 1, Some(Error::Entropy)),
        (&repeated_second, &[false, true], 2, 1, Some(Error::Semantic)),
    ];
    for (index, (keys, verdicts, called, reservations, error)) in cases.into_iter().enumerate() {
        let new = accounts_shape(&fixture, 0, keys, Some(verdicts));
        let old = accounts_shape(&fixture, 1, keys, Some(verdicts));
        assert_eq!(new, old, "case {index}");
        let pointer_free = accounts_shape(&fixture, 2, keys, Some(verdicts));
        assert_eq!(pointer_free, old, "case {index}, pointer-free entry");
        assert_eq!(new.0.err(), error, "case {index}");
        // Attempt k asks for its key once, when k reservations exist, in order.
        assert_eq!(new.1, (0..called).map(|k| (k, k.min(reservations))).collect::<Vec<_>>(), "case {index}");
        assert_eq!(new.3.len(), reservations, "case {index}");
        let mut want: Vec<[u8; 32]> = keys[..reservations].to_vec();
        want.sort();
        assert_eq!(new.3, want, "case {index}");
        // A forced verdict runs no check, so no check time exists when the callback is dropped.
        assert_eq!(new.4, Some(0), "case {index}");
    }
    // The real checker: one check time per entered attempt has reached this thread's store before the
    // callback is dropped, in both forms (the attempt count itself is random and is not compared).
    for form in [0u8, 1, 2] {
        let keys: [[u8; 32]; prover::ATTEMPT_CAP] = core::array::from_fn(|k| core::array::from_fn(|i| (29 * k + 3 * i + 5) as u8));
        let shape = accounts_shape(&fixture, form, &keys, None);
        let (attempts, _, _) = shape.0.expect("accepted within the cap");
        assert_eq!(shape.1.len(), attempts);
        // pv-r4c: the pointer-free entry (form 2) is the client of record and carries no telemetry any more:
        // no check time reaches this thread's store. The two pointer forms are unchanged.
        assert_eq!(shape.4, Some(if form == 2 { 0 } else { attempts }), "form {form}");
    }
}

// ---------------------------------------------------------------------------
// pv-r3a (review item 3): the pointer shell `prove_for_proof_account_nonces_timed` against its generic twin
// with a second `Digest32` implementation that is not `LegacyHashFn` (a struct computing the same SHA-256).
// The two private seeds of an attempt come from the OS in both, so the proof bytes are not compared; the
// result shape, the entered nonces in order, the reservations and the number of check times are.

#[derive(Clone, Copy)]
struct Sha256Twin;
impl Digest32 for Sha256Twin {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        use sha2::{Digest, Sha256};
        let mut state = Sha256::new();
        for part in parts {
            state.update(part);
        }
        state.finalize().into()
    }
}

#[test]
fn pv_r3a_nonces_shell_matches_generic_twin() {
    let fixture = r0_fixture::prepare(false);
    let keys: [[u8; 32]; prover::ATTEMPT_CAP] = core::array::from_fn(|k| core::array::from_fn(|i| (11 * k + 5 * i + 9) as u8));
    let mut repeated = keys;
    repeated[2] = keys[0];
    let cases: [(&[[u8; 32]; prover::ATTEMPT_CAP], Option<&[bool]>); 5] = [
        (&keys, Some(&[true])),
        (&keys, Some(&[false, false, true])),
        (&keys, Some(&[false; 9])),
        (&repeated, Some(&[false; 9])),
        (&keys, None),
    ];
    for (index, (nonces, verdicts)) in cases.into_iter().enumerate() {
        let run = |pointer: bool| {
            let mut id = [0u8; 16];
            getrandom::fill(&mut id).unwrap();
            let directory = std::env::temp_dir().join(alloc::format!("RealR1-client-r3a-twin-{id:02x?}"));
            let mut ledger = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
            prover::test_hooks::clear();
            if let Some(verdicts) = verdicts {
                prover::test_hooks::force(verdicts);
            }
            let mut times = prover::CheckTimesLog::default();
            let out = if pointer {
                prove_for_proof_account_nonces_timed(fixture.public(), &fixture.compiled, HOST_HASH, &mut ledger, nonces, &mut times)
            } else {
                prove_for_proof_account_nonces_timed_with_digest(fixture.public(), &fixture.compiled, Sha256Twin, &mut ledger, nonces, &mut times)
            };
            let entered: Vec<_> = prover::test_hooks::attempts().into_iter().map(|a| (a.mask_nonce, a.forced_verdict, a.pole, a.exhausted)).collect();
            prover::test_hooks::clear();
            drop(ledger);
            let mut reserved = Vec::new();
            for entry in std::fs::read_dir(&directory).unwrap() {
                let record = std::fs::read(entry.unwrap().path()).unwrap();
                reserved.push(<[u8; 32]>::try_from(&record[48..80]).unwrap());
            }
            reserved.sort();
            let _ = std::fs::remove_dir_all(&directory);
            (out.map(|found| (found.attempts, found.audit, found.proof.len())), entered, reserved, times.len())
        };
        let shell = run(true);
        let twin = run(false);
        if verdicts.is_some() {
            assert_eq!(shell, twin, "case {index}");
        } else {
            // The real checker: the attempt count is random; each form is checked against itself.
            for shape in [&shell, &twin] {
                let (attempts, _, length) = shape.0.expect("accepted within the cap");
                assert_eq!((shape.1.len(), shape.2.len(), shape.3, length), (attempts, attempts, attempts, crate::verifier::PROOF_BYTES));
            }
        }
    }
}

/// pv-r3a: `prove_for_proof_accounts_sha256_timed` called directly (explicit provider and log) against the shell
/// `prove_for_proof_accounts_sha256` and the pointer entry, with forced verdicts: result shape, the nonces of the
/// entered attempts in order, the calls of the key callback, reservations; the explicit log is not handed to
/// the thread's store. OS seeds, so proof bytes are not compared.
#[test]
fn pv_r3a_sha256_timed_entry_direct() {
    let fixture = r0_fixture::prepare(true);
    let keys: [[u8; 32]; prover::ATTEMPT_CAP] = core::array::from_fn(|k| core::array::from_fn(|i| (13 * k + 7 * i + 3) as u8));
    for (index, verdicts) in [&[true][..], &[false, false, true][..], &[false; 9][..]].into_iter().enumerate() {
        let shell = accounts_shape(&fixture, 2, &keys, Some(verdicts));
        let pointer = accounts_shape(&fixture, 0, &keys, Some(verdicts));
        assert_eq!(shell, pointer, "case {index}");
        let mut id = [0u8; 16];
        getrandom::fill(&mut id).unwrap();
        let directory = std::env::temp_dir().join(alloc::format!("RealR1-client-r3a-timed-{id:02x?}"));
        let mut ledger = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
        prover::test_hooks::clear();
        prover::test_hooks::force(verdicts);
        let _ = prover::take_check_times();
        let mut calls = Vec::new();
        let mut provider = ProofAccountAttemptSecrets { entropy: aspis_prover::state_only_entropy::OsEntropy {}, proof_account: |k: usize| { calls.push((k, std::fs::read_dir(&directory).unwrap().count())); keys[k] } };
        let mut log = prover::CheckTimesLog::default();
        let out = prove_for_proof_accounts_sha256_timed(fixture.public(), &fixture.compiled, &mut ledger, &mut provider, &mut log);
        drop(provider);
        let entered: Vec<[u8; 32]> = prover::test_hooks::attempts().iter().map(|a| a.mask_nonce).collect();
        prover::test_hooks::clear();
        assert_eq!(prover::take_check_times().len(), 0);
        assert_eq!(log.len(), 0, "a forced verdict runs no check");
        drop(ledger);
        let mut reserved = Vec::new();
        for entry in std::fs::read_dir(&directory).unwrap() {
            let record = std::fs::read(entry.unwrap().path()).unwrap();
            reserved.push(<[u8; 32]>::try_from(&record[48..80]).unwrap());
        }
        reserved.sort();
        let _ = std::fs::remove_dir_all(&directory);
        assert_eq!((out.map(|found| (found.attempts, found.audit, found.proof.len())), calls, entered, reserved), (shell.0, shell.1, shell.2, shell.3), "case {index}");
    }
}

// ---------------------------------------------------------------------------
// pv-r4c: `prove_for_proof_accounts_sha256` is the entry of the client of record: the check of each attempt is
// `prover::CoreCheck` (the pure core behind the panic catch `prover::r1p_verdict_or_reject`), with no
// `CheckTimesShell`. The timed form `prove_for_proof_accounts_sha256_timed` is kept.

/// The real checker, OS seeds (so no byte comparison here): the entry of record publishes a verifying proof,
/// asks for one key per entered attempt, reserves one nonce per entered attempt and leaves nothing in this
/// thread's check-time store; the timed form on fresh keys leaves one duration record per attempt in its log.
#[test]
fn pv_r4c_client_entry_runs_the_core_check_without_telemetry() {
    let fixture = r0_fixture::prepare(true);
    prover::test_hooks::clear();
    let _ = prover::take_check_times();
    let keys: [[u8; 32]; prover::ATTEMPT_CAP] = core::array::from_fn(|k| core::array::from_fn(|i| (19 * k + 5 * i + 7) as u8));
    let mut ledger = aspis_prover::state_only_hiding::InMemoryStateOnlyMaskNonceStore::default();
    let mut calls = Vec::new();
    let result = prove_for_proof_accounts_sha256(fixture.public(), &fixture.compiled, &mut ledger, |k| { calls.push(k); keys[k] })
        .expect("accepted within the cap");
    assert_eq!(prover::take_check_times().len(), 0);
    assert_eq!(calls, (0..result.attempts).collect::<Vec<_>>());
    let public_bytes = fixture.public().public_bytes().unwrap();
    for (k, key) in keys.iter().enumerate() {
        // A second reservation of an entered attempt's nonce is refused; the others are free.
        assert_eq!(ledger.reserve(HOST_HASH(&[&public_bytes]), *key), k >= result.attempts, "key {k}");
    }
    let bytes = aspis_statement::pool_v1::encode_pool_v1_pair_forest_terminal_statement_v1(&fixture.statement).unwrap();
    let checkpoint = crate::verifier::tx1(fixture.public(), &bytes, &result.proof, crate::verifier::SPLIT, LegacyHashFn(HOST_HASH), None).unwrap();
    crate::verifier::tx2(&bytes, &result.proof, &checkpoint, LegacyHashFn(HOST_HASH), None).unwrap();
    crate::dense::verify(fixture.public(), &result.proof, HOST_HASH).unwrap();
    let fresh: [[u8; 32]; prover::ATTEMPT_CAP] = core::array::from_fn(|k| core::array::from_fn(|i| (23 * k + 3 * i + 11) as u8));
    let mut provider = ProofAccountAttemptSecrets { entropy: aspis_prover::state_only_entropy::OsEntropy {}, proof_account: |k: usize| fresh[k] };
    let mut log = prover::CheckTimesLog::default();
    let timed = prove_for_proof_accounts_sha256_timed(fixture.public(), &fixture.compiled, &mut ledger, &mut provider, &mut log)
        .expect("accepted within the cap");
    assert_eq!(log.len(), timed.attempts);
    assert_eq!(prover::take_check_times().len(), 0);
    std::println!("PV_R4C_ENTRY core attempts {} timed attempts {}", result.attempts, timed.attempts);
}

/// The deterministic `getrandom` interposer of evidence/pv-aspis-r4c-20261115/tools/detrng.c (INSECURE, test
/// only), found in the running process when the test binary was started with `LD_PRELOAD=detrng.so`.
#[cfg(target_os = "linux")]
mod detrng {
    use core::ffi::{c_char, c_int, c_void};
    extern "C" {
        fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    }
    pub struct Shim {
        arm: unsafe extern "C" fn(*const u8, c_int),
        disarm: unsafe extern "C" fn(),
        stats: unsafe extern "C" fn(*mut u64),
    }
    pub fn load() -> Option<Shim> {
        // SAFETY: `dlsym` on the default handle (null with glibc) with NUL-terminated names; the three symbols
        // have the C signatures declared in detrng.c.
        unsafe {
            let find = |name: &core::ffi::CStr| dlsym(core::ptr::null_mut(), name.as_ptr());
            let (arm, disarm, stats) = (find(c"aspis_detrng_arm"), find(c"aspis_detrng_disarm"), find(c"aspis_detrng_stats"));
            if arm.is_null() || disarm.is_null() || stats.is_null() {
                return None;
            }
            Some(Shim { arm: core::mem::transmute(arm), disarm: core::mem::transmute(disarm), stats: core::mem::transmute(stats) })
        }
    }
    impl Shim {
        /// Runs `f` with the OS draws served from the stream of `seed`; returns its result and the draws made
        /// while armed: [calls, bytes, digest of the lengths and bytes served].
        pub fn armed<T>(&self, seed: &[u8; 32], f: impl FnOnce() -> T) -> (T, [u64; 3]) {
            let mut out = [0u64; 6];
            // SAFETY: as in `load`; `out` has the six cells `aspis_detrng_stats` writes.
            unsafe { (self.arm)(seed.as_ptr(), 0) };
            let value = f();
            unsafe {
                (self.stats)(out.as_mut_ptr());
                (self.disarm)();
            }
            (value, [out[0], out[1], out[2]])
        }
    }
}

/// Run only under the interposer (ignored otherwise): with the same stream of OS draws, the entry of record
/// (`CoreCheck`), the timed form (`CheckTimesLog`) and the pointer entry `prove_for_proof_accounts` with
/// `HOST_HASH` return the same proof bytes, audit and attempt count, and make the same OS draws.
#[cfg(target_os = "linux")]
#[test]
#[ignore]
fn pv_r4c_entries_same_proof_bytes_under_detrng() {
    use sha2::{Digest, Sha256};
    let shim = detrng::load().expect("run with LD_PRELOAD=detrng.so (evidence/pv-aspis-r4c-20261115/tools/detrng.c)");
    let hex = |bytes: &[u8]| bytes.iter().map(|b| alloc::format!("{b:02x}")).collect::<alloc::string::String>();
    prover::test_hooks::clear();
    for withdrawal in [false, true] {
        let fixture = r0_fixture::prepare(withdrawal);
        for seed_byte in [0x31u8, 0x52] {
            let seed = [seed_byte; 32];
            let keys: [[u8; 32]; prover::ATTEMPT_CAP] = core::array::from_fn(|k| core::array::from_fn(|i| (seed_byte as usize + 31 * k + 3 * i) as u8 | 1));
            let _ = prover::take_check_times();
            let mut ledger = aspis_prover::state_only_hiding::InMemoryStateOnlyMaskNonceStore::default();
            let (core, core_draws) = shim.armed(&seed, || prove_for_proof_accounts_sha256(fixture.public(), &fixture.compiled, &mut ledger, |k| keys[k]));
            let core = core.expect("accepted within the cap");
            assert_eq!(prover::take_check_times().len(), 0);
            std::println!("PV_R4C_SHIM withdrawal={withdrawal} seed={seed_byte:#x} entry=core attempts={} draws={core_draws:?} proof_sha256={}", core.attempts, hex(&Sha256::digest(&core.proof)));
            assert!(core_draws[0] > 0 && core_draws[1] == 64 * core.attempts as u64, "two 32-byte OS draws per entered attempt, from the interposer");

            let mut ledger = aspis_prover::state_only_hiding::InMemoryStateOnlyMaskNonceStore::default();
            let mut provider = ProofAccountAttemptSecrets { entropy: aspis_prover::state_only_entropy::OsEntropy {}, proof_account: |k: usize| keys[k] };
            let mut log = prover::CheckTimesLog::default();
            let (timed, timed_draws) = shim.armed(&seed, || prove_for_proof_accounts_sha256_timed(fixture.public(), &fixture.compiled, &mut ledger, &mut provider, &mut log));
            let timed = timed.expect("accepted within the cap");
            std::println!("PV_R4C_SHIM withdrawal={withdrawal} seed={seed_byte:#x} entry=timed attempts={} draws={timed_draws:?} proof_sha256={}", timed.attempts, hex(&Sha256::digest(&timed.proof)));
            assert_eq!(log.len(), timed.attempts);
            assert_eq!((&core.proof, core.audit, core.attempts, core_draws), (&timed.proof, timed.audit, timed.attempts, timed_draws), "core against timed");

            let directory = std::env::temp_dir().join(alloc::format!("RealR1-client-r4c-{}-{withdrawal}-{seed_byte}", std::process::id()));
            let mut durable = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
            let (pointer, pointer_draws) = shim.armed(&seed, || prove_for_proof_accounts(fixture.public(), &fixture.compiled, HOST_HASH, &mut durable, |k| keys[k]));
            drop(durable);
            let _ = std::fs::remove_dir_all(&directory);
            let pointer = pointer.expect("accepted within the cap");
            std::println!("PV_R4C_SHIM withdrawal={withdrawal} seed={seed_byte:#x} entry=pointer attempts={} draws={pointer_draws:?} proof_sha256={}", pointer.attempts, hex(&Sha256::digest(&pointer.proof)));
            assert_eq!(prover::take_check_times().len(), pointer.attempts);
            assert_eq!((&core.proof, core.audit, core.attempts, core_draws), (&pointer.proof, pointer.audit, pointer.attempts, pointer_draws), "core against the pointer entry");
        }
    }
}

#[cfg(test)]
mod pv_testgaps_20261115 {
    use super::*;
#[test]
fn real_checker_nonces_cross_compare() {
    let fixture = r0_fixture::prepare(false);
    let keys: [[u8; 32]; prover::ATTEMPT_CAP] = core::array::from_fn(|k| core::array::from_fn(|i| (11 * k + 5 * i + 9) as u8));
    let cases: [(&[[u8; 32]; prover::ATTEMPT_CAP], Option<&[bool]>); 1] = [(&keys,None)];
    for (index, (nonces, verdicts)) in cases.into_iter().enumerate() {
        let run = |pointer: bool| {
            let mut id = [0u8; 16];
            getrandom::fill(&mut id).unwrap();
            let directory = std::env::temp_dir().join(alloc::format!("RealR1-client-r3a-twin-{id:02x?}"));
            let mut ledger = DurableStateOnlyMaskNonceStore::open(&directory).unwrap();
            prover::test_hooks::clear();
            if let Some(verdicts) = verdicts {
                prover::test_hooks::force(verdicts);
            }
            let mut times = prover::CheckTimesLog::default();
            let out = if pointer {
                prove_for_proof_account_nonces_timed(fixture.public(), &fixture.compiled, HOST_HASH, &mut ledger, nonces, &mut times)
            } else {
                prove_for_proof_account_nonces_timed_with_digest(fixture.public(), &fixture.compiled, Sha256Twin, &mut ledger, nonces, &mut times)
            };
            let entered: Vec<_> = prover::test_hooks::attempts().into_iter().map(|a| (a.mask_nonce, a.forced_verdict, a.pole, a.exhausted)).collect();
            prover::test_hooks::clear();
            drop(ledger);
            let mut reserved = Vec::new();
            for entry in std::fs::read_dir(&directory).unwrap() {
                let record = std::fs::read(entry.unwrap().path()).unwrap();
                reserved.push(<[u8; 32]>::try_from(&record[48..80]).unwrap());
            }
            reserved.sort();
            let _ = std::fs::remove_dir_all(&directory);
            (out.map(|found| (found.attempts, found.audit, found.proof.len())), entered, reserved, times.len())
        };
        let shell = run(true);
        let twin = run(false);
        assert_eq!(shell,twin,"real checker case {index}: result/error, entered attempts, ledger and log count");
        let (attempts,_,length)=shell.0.expect("accepted within cap");
        assert_eq!((shell.1.len(),shell.2.len(),shell.3,length),(attempts,attempts,attempts,crate::verifier::PROOF_BYTES));
    }
}
}
