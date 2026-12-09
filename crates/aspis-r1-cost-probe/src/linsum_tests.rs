//! linsum-20261201 equality harness (cfg(test)). The folded sumcheck prover against the original one:
//! 1. claims: every claim the folded prover hands to the composition equals `point_claims` at the same point,
//!    for prefixes that include 0, 1 and P - 1 limbs;
//! 2. sumcheck: random columns and a synthetic composition, honest and wrong claims and composition failures at
//!    chosen calls; same result, record bytes (the 28 coefficients of every round), transcript state and the same
//!    sequence of composition inputs;
//! 3. whole prover: the retry loop on the r0 fixture, transfer and withdrawal, 200 seeds each, every tenth seed
//!    with a forced rejection of the first attempt; same result and proof bytes with the original sumcheck
//!    (`use_reference_sumcheck(true)`) and with the folded one.
use super::*;
use alloc::vec::Vec;
use crate::host_semantic::point_claims;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    fn m31(&mut self) -> M31 {
        match self.next() % 16 {
            0 => M31::ZERO,
            1 => M31::ONE,
            2 => M31(aspis_core::field::P - 1),
            _ => M31((self.next() % aspis_core::field::P as u64) as u32),
        }
    }
    fn qm31(&mut self) -> QM31 {
        QM31 { c0: CM31::new(self.m31(), self.m31()), c1: CM31::new(self.m31(), self.m31()) }
    }
    /// A challenge-like value; sometimes exactly 0 or 1 (the Boolean special case of the original evaluator).
    fn coordinate(&mut self) -> QM31 {
        match self.next() % 8 {
            0 => QM31::ZERO,
            1 => QM31::ONE,
            _ => self.qm31(),
        }
    }
}

fn random_columns(rng: &mut Rng) -> [Vec<QM31>; 29] {
    core::array::from_fn(|_| (0..1024).map(|_| rng.qm31()).collect())
}

fn host() -> crate::prover::HostSha256 {
    crate::prover::HostSha256
}

#[test]
fn folded_claims_equal_point_claims() {
    let mut rng = Rng(0x11a5_0001);
    for case in 0..6 {
        let columns = random_columns(&mut rng);
        let prefix: [QM31; 10] = core::array::from_fn(|_| rng.coordinate());
        let mut tables = Folded::new(&columns);
        for round in 0..10u32 {
            let mut point = prefix;
            let seen = core::cell::Cell::new(0usize);
            let mut compose = |claims: &[[QM31; 29]; 3], p: &[QM31; 10]| {
                assert_eq!(*claims, point_claims(&columns, p).unwrap(), "case {case} round {round} call {}", seen.get());
                seen.set(seen.get() + 1);
                Ok(claims[0][3].add(claims[1][5].mul(claims[2][7])).add(p[round as usize]))
            };
            let folded = folded_round_values(&tables, &columns, &mut point, round, &mut compose).unwrap();
            assert_eq!(seen.get(), 28 << (9 - round));
            let mut reference_point = prefix;
            let reference = round_values(&mut reference_point, round, &mut |p: &[QM31; 10]| {
                let claims = point_claims(&columns, p)?;
                Ok(claims[0][3].add(claims[1][5].mul(claims[2][7])).add(p[round as usize]))
            })
            .unwrap();
            assert_eq!(folded, reference);
            assert_eq!(point, reference_point);
            if round < 9 {
                tables.fold(round, prefix[round as usize]);
            }
        }
    }
}

#[test]
fn carried_claims_equal_the_row_evaluator() {
    let mut rng = Rng(0x11a5_0002);
    let columns = random_columns(&mut rng);
    for _ in 0..200 {
        let mut q: [QM31; 10] = core::array::from_fn(|_| rng.coordinate());
        let boolean_tail = (rng.next() % 11) as usize;
        for c in 10 - boolean_tail..10 {
            q[c] = if rng.next() % 2 == 0 { QM31::ZERO } else { QM31::ONE };
        }
        let got = carried_claims(&columns, &q);
        for lane in 0..29 {
            assert_eq!(Some(got[lane]), aspis_statement::multilinear_evaluate_qm31(&columns[lane], &q));
        }
    }
}

/// A composition of the three claim sets and the point, of degree at most 13 in each round variable, and the
/// running digest of its inputs.
struct Synthetic {
    picks: [usize; 8],
    k: QM31,
    calls: usize,
    fail_at: Option<usize>,
    digest: [u8; 32],
}
impl Synthetic {
    fn new(rng: &mut Rng, fail_at: Option<usize>) -> Synthetic {
        Synthetic { picks: core::array::from_fn(|_| (rng.next() % 29) as usize), k: rng.qm31(), calls: 0, fail_at, digest: [0; 32] }
    }
    fn value(&self, c: &[[QM31; 29]; 3], p: &[QM31; 10]) -> QM31 {
        let s = &self.picks;
        c[0][s[0]]
            .mul(c[1][s[1]])
            .add(c[2][s[2]].mul(p[s[3] % 10]))
            .add(c[0][s[4]].mul(c[2][s[5]]).mul(c[1][s[6]]))
            .add(self.k.mul(p[8]).mul(p[9]).mul(c[1][s[7]]))
    }
    fn call(&mut self, c: &[[QM31; 29]; 3], p: &[QM31; 10]) -> Result<QM31, Error> {
        let at = self.calls;
        self.calls += 1;
        let mut bytes = Vec::with_capacity(97 * 16);
        for set in c {
            for x in set {
                let mut b = [0; 16];
                x.write_le_bytes(&mut b);
                bytes.extend_from_slice(&b);
            }
        }
        for x in p {
            let mut b = [0; 16];
            x.write_le_bytes(&mut b);
            bytes.extend_from_slice(&b);
        }
        self.digest = aspis_prover::host_hashv(&[&self.digest, &bytes]);
        if self.fail_at == Some(at) {
            return Err(Error::Terminal);
        }
        Ok(self.value(c, p))
    }
}

fn honest_claim(columns: &[Vec<QM31>; 29], s: &Synthetic) -> QM31 {
    let mut sum = QM31::ZERO;
    for a in 0..1024usize {
        let p: [QM31; 10] = core::array::from_fn(|i| if (a >> (9 - i)) & 1 == 1 { QM31::ONE } else { QM31::ZERO });
        sum = sum.add(s.value(&point_claims(columns, &p).unwrap(), &p));
    }
    sum
}

fn transcript_at_row_15() -> SemanticTranscript<crate::prover::HostSha256> {
    let mut t = SemanticTranscript::new(host(), b"linsum public", &[9u8; 32]).unwrap();
    for row in 0..15u8 {
        let size = wire::row_shape(row).unwrap().1;
        // Canonical payload (row 14 is a field element): zeros with a small first byte.
        let mut payload = alloc::vec![0u8; size];
        if size > 0 {
            payload[0] = row + 1;
        }
        let framed = wire::record(row, &payload).unwrap();
        t.semantic(row, &framed).unwrap();
    }
    t
}

type Outcome = (Result<([QM31; 10], QM31), Error>, Vec<u8>, [u8; 32], u8, usize, [u8; 32]);

fn run_synthetic(columns: &[Vec<QM31>; 29], seed: u64, claim: Option<QM31>, fail_at: Option<usize>, folded: bool) -> Outcome {
    let mut s = Synthetic::new(&mut Rng(seed), fail_at);
    let claim = claim.unwrap_or_else(|| honest_claim(columns, &s));
    let mut t = transcript_at_row_15();
    let mut out = alloc::vec![0xa5u8];
    let result = if folded {
        prove_sumcheck_folded(&mut t, &mut out, claim, columns, |c, p| s.call(c, p))
    } else {
        prove_sumcheck(&mut t, &mut out, claim, |p| {
            let c = point_claims(columns, p)?;
            s.call(&c, p)
        })
    };
    (result, out, t.state(), t.next_row(), s.calls, s.digest)
}

fn synthetic_range(lo: u64, hi: u64) {
    let mut completed = 0;
    let mut rejected = 0;
    for seed in lo..hi {
        let columns = random_columns(&mut Rng(0x5eed_0000 + seed));
        let a = run_synthetic(&columns, seed, None, None, false);
        let b = run_synthetic(&columns, seed, None, None, true);
        assert_eq!(a, b, "seed {seed}");
        // 10 records of 28 coefficients each, after the leading marker byte.
        if a.0.is_ok() {
            completed += 1;
        } else {
            rejected += 1;
        }
    }
    std::println!("linsum synthetic seeds {lo}..{hi}: identical; completed {completed}, ended in an error {rejected}");
}

#[test]
fn synthetic_sumcheck_seeds_0_32() {
    synthetic_range(0, 32);
}
#[test]
fn synthetic_sumcheck_seeds_32_64() {
    synthetic_range(32, 64);
}

#[test]
fn synthetic_sumcheck_errors_and_wrong_claims() {
    let total = 28 * 1023 + 1;
    for seed in 100..104u64 {
        let columns = random_columns(&mut Rng(0x5eed_0000 + seed));
        let s = Synthetic::new(&mut Rng(seed), None);
        let claim = honest_claim(&columns, &s);
        let wrong = Some(claim.add(QM31::ONE));
        assert_eq!(run_synthetic(&columns, seed, wrong, None, false), run_synthetic(&columns, seed, wrong, None, true));
        for k in [0usize, 1, 511, 512, 28 * 512 - 1, 28 * 512 + 5, total - 29, total - 2, total - 1] {
            let a = run_synthetic(&columns, seed, Some(claim), Some(k), false);
            let b = run_synthetic(&columns, seed, Some(claim), Some(k), true);
            assert_eq!(a, b, "seed {seed} fail_at {k}");
        }
    }
    // A short column: the folded entry falls back to the original prover, whose first oracle call fails.
    let mut columns = random_columns(&mut Rng(7));
    columns[13].truncate(1023);
    let a = run_synthetic(&columns, 7, Some(QM31::ONE), None, false);
    let b = run_synthetic(&columns, 7, Some(QM31::ONE), None, true);
    assert_eq!(a, b);
    assert_eq!(a.0, Err(Error::Public));
}

#[cfg(feature = "r1p-check")]
mod whole_prover {
    use alloc::vec::Vec;
    use crate::prover::{self, test_hooks, AttemptSecretsProvider};
    use crate::transport::Variant;
    use crate::verifier::Error;
    use aspis_prover::{r0_fixture, state_only_entropy::StateOnlyAttemptSecrets, state_only_hiding::InMemoryStateOnlyMaskNonceStore};

    struct Seeded {
        seed: u64,
        withdrawal: bool,
    }
    impl AttemptSecretsProvider for Seeded {
        fn attempt_secrets(&mut self, k: usize) -> Result<StateOnlyAttemptSecrets, Error> {
            let part = |i: u8| {
                aspis_prover::host_hashv(&[b"linsum-20261201", &self.seed.to_le_bytes(), &[self.withdrawal as u8, k as u8, i]])
            };
            Ok(StateOnlyAttemptSecrets::deterministic_spend_fixture(part(0), part(1), part(2)))
        }
    }

    #[derive(Debug, PartialEq)]
    struct Run {
        result: Result<(Vec<u8>, usize), Error>,
        attempts: Vec<([u8; 32], Option<[u8; 32]>, Option<bool>, Option<bool>, bool, bool)>,
    }

    fn run(fixture: &r0_fixture::Fixture, withdrawal: bool, seed: u64, verdicts: &[bool], reference: bool) -> Run {
        test_hooks::clear();
        test_hooks::force(verdicts);
        crate::host_sumcheck::use_reference_sumcheck(reference);
        let mut store = InMemoryStateOnlyMaskNonceStore::default();
        let mut provider = Seeded { seed, withdrawal };
        let result = prover::prove_masked_retrying_from_timed_with_digest(
            fixture.public(),
            &fixture.compiled,
            Variant::S2,
            prover::HostSha256,
            &mut store,
            &mut provider,
            &mut prover::NonDegenerateCheck,
        )
        .map(|r| (r.proof, r.attempts));
        crate::host_sumcheck::use_reference_sumcheck(false);
        let attempts = test_hooks::attempts()
            .into_iter()
            .map(|a| (a.mask_nonce, a.c1_root, a.forced_verdict, a.guard4, a.pole, a.exhausted))
            .collect();
        test_hooks::clear();
        Run { result, attempts }
    }

    fn range(withdrawal: bool, lo: u64, hi: u64) {
        let fixture = r0_fixture::prepare(withdrawal);
        let (mut forced, mut natural, mut digest) = (0, 0, [0u8; 32]);
        for seed in lo..hi {
            // Every tenth seed: the first attempt is rejected (forced verdict) and redone.
            let verdicts: &[bool] = if seed % 10 == 0 { &[false, true] } else { &[true] };
            let old = run(&fixture, withdrawal, seed, verdicts, true);
            let new = run(&fixture, withdrawal, seed, verdicts, false);
            assert_eq!(old, new, "withdrawal {withdrawal} seed {seed}");
            let (proof, attempts) = new.result.as_ref().expect("accepted proof");
            if seed % 10 == 0 {
                assert!(*attempts >= 2, "forced retry ran");
                assert_eq!(new.attempts[0].2, Some(false));
                forced += 1;
            }
            natural += new.attempts.iter().filter(|a| a.2.is_none()).count();
            if seed == lo {
                crate::dense::verify(fixture.public(), proof, aspis_prover::HOST_HASH).expect("dense verifier");
            }
            digest = aspis_prover::host_hashv(&[&digest, proof]);
        }
        let hex: alloc::string::String = digest.iter().map(|b| alloc::format!("{b:02x}")).collect();
        std::println!(
            "linsum whole-prover {} seeds {lo}..{hi}: identical; forced retries {forced}, attempts rejected before the verdict {natural}, proof-chain digest {hex}",
            if withdrawal { "withdrawal" } else { "transfer" }
        );
    }

    macro_rules! shards {
        ($($name:ident: $w:expr, $lo:expr, $hi:expr;)*) => { $( #[test] fn $name() { range($w, $lo, $hi); } )* };
    }
    shards! {
        transfer_000_025: false, 0, 25; transfer_025_050: false, 25, 50;
        transfer_050_075: false, 50, 75; transfer_075_100: false, 75, 100;
        transfer_100_125: false, 100, 125; transfer_125_150: false, 125, 150;
        transfer_150_175: false, 150, 175; transfer_175_200: false, 175, 200;
        withdrawal_000_025: true, 0, 25; withdrawal_025_050: true, 25, 50;
        withdrawal_050_075: true, 50, 75; withdrawal_075_100: true, 75, 100;
        withdrawal_100_125: true, 100, 125; withdrawal_125_150: true, 125, 150;
        withdrawal_150_175: true, 150, 175; withdrawal_175_200: true, 175, 200;
    }
}
