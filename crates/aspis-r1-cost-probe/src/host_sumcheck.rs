//! UNPROVED COST PROBE. Isolated semantic interpolation prover.

    use alloc::vec::Vec;
    use aspis_core::field::{WideExact, CM31, M31, QM31};
    use crate::r1_wire::{self as wire, Error, SemanticTranscript};
    use aspis_core::state_only_sumcheck::{
        evaluate_state_only_polynomial, state_only_boundary_sum,
    };

    /// R0 keeps all 28 coefficients on the wire, embedded in E. This is the
    /// same interpolation used by the legacy prover, with a new row driver.
    pub(crate) fn interpolate(values: &[QM31; 28]) -> [QM31; 28] {
        let mut out = [QM31::ZERO; 28];
        let mut i = 0;
        while i < 28 {
            let mut basis = [M31::ZERO; 28];
            basis[0] = M31::ONE;
            let denominator = lagrange_basis(&mut basis, i);
            let scale = values[i].mul_m31(denominator.inv());
            accumulate_scaled(&mut out, &basis, scale);
            i += 1;
        }
        out
    }

    // Extraction helpers (pv-rw-b-20261110): the pinned loop nest of
    // `interpolate`, one counted loop per function, same arithmetic in the same
    // order. The conditional read `basis[k - 1]` lives in `basis_cell`: inline
    // in the k loop it is rejected by Aeneas (Internal error or 1991 crash).

    /// Multiplies `basis` by (X - j) for every j != i, in ascending j, and
    /// returns the product of (i - j) over the same j.
    fn lagrange_basis(basis: &mut [M31; 28], i: usize) -> M31 {
        let mut degree = 0;
        let mut denominator = M31::ONE;
        let mut j = 0;
        while j < 28 {
            if i != j {
                multiply_by_root(basis, degree, j);
                degree += 1;
                denominator = denominator.mul(M31(i as u32).sub(M31(j as u32)));
            }
            j += 1;
        }
        denominator
    }

    /// basis(X) := basis(X) * (X - j) for a basis of degree `degree`; cells
    /// k = degree + 1 down to 0, as in the pinned `(0..=degree + 1).rev()`.
    fn multiply_by_root(basis: &mut [M31; 28], degree: usize, j: usize) {
        let root = M31(j as u32);
        let mut k = degree + 2;
        while k > 0 {
            k -= 1;
            let next = basis_cell(basis, k, root);
            basis[k] = next;
        }
    }

    fn basis_cell(basis: &[M31; 28], k: usize, root: M31) -> M31 {
        let shifted = if k == 0 { M31::ZERO } else { basis[k - 1] };
        shifted.sub(basis[k].mul(root))
    }

    fn accumulate_scaled(out: &mut [QM31; 28], basis: &[M31; 28], scale: QM31) {
        let mut k = 0;
        while k < 28 {
            out[k] = out[k].add(scale.mul_m31(basis[k]));
            k += 1;
        }
    }

    pub fn prove_sumcheck<H: aspis_core::Digest32>(
        transcript: &mut SemanticTranscript<H>,
        output: &mut Vec<u8>,
        initial_claim: QM31,
        mut oracle: impl FnMut(&[QM31; 10]) -> Result<QM31, Error>,
    ) -> Result<([QM31; 10], QM31), Error> {
        let mut point = [QM31::ZERO; 10];
        let mut running = initial_claim;
        // pv-r3a: the round number is a `u32` in the private helpers (it is a shift amount in `sample_sum`
        // and `set_suffix`); it was a `usize`.
        let mut round = 0u32;
        while round < 10 {
            running = prove_round(transcript, output, &mut point, running, round, &mut oracle)?;
            round += 1;
        }
        if oracle(&point)? != running {
            return Err(Error::Terminal);
        }
        Ok((point, running))
    }

    // Extraction helpers (pv-rw-b-20261110) for `prove_sumcheck`: the pinned
    // loop nest split into one counted loop per function, the oracle passed as
    // `&mut F`. Oracle call order, transcript/record order and first error are
    // the pinned ones.

    /// One sumcheck round: the 28 sample sums, the round polynomial, its
    /// boundary check, the framed record, the challenge and the new claim.
    fn prove_round<H: aspis_core::Digest32, F: FnMut(&[QM31; 10]) -> Result<QM31, Error>>(
        transcript: &mut SemanticTranscript<H>,
        output: &mut Vec<u8>,
        point: &mut [QM31; 10],
        running: QM31,
        round: u32,
        oracle: &mut F,
    ) -> Result<QM31, Error> {
        let values = round_values(point, round, oracle)?;
        let polynomial = interpolate(&values);
        if state_only_boundary_sum(&polynomial) != running {
            return Err(Error::Boundary { round: round as usize });
        }
        // pv-r3a: the slice form of `encode_values` (no array handed by value to an iterator interface).
        let framed = wire::record(15 + round as u8, &wire::encode_value_slice(&wide_values(&polynomial)))?;
        point[round as usize] = transcript.semantic(15 + round as u8, &framed)?; crate::prover::check_extra_mask_challenges(round, point)?;
        output.extend_from_slice(&framed);
        Ok(evaluate_state_only_polynomial(&polynomial, point[round as usize]))
    }

    /// `polynomial.map(WideExact::from_qm31)` as a counted loop.
    fn wide_values(polynomial: &[QM31; 28]) -> [WideExact; 28] {
        let mut out = [WideExact::ZERO; 28];
        let mut i = 0;
        while i < 28 {
            out[i] = WideExact::from_qm31(polynomial[i]);
            i += 1;
        }
        out
    }

    /// Sample sums in sample order; the oracle is called in the pinned order
    /// and the first oracle error is returned unchanged.
    fn round_values<F: FnMut(&[QM31; 10]) -> Result<QM31, Error>>(
        point: &mut [QM31; 10],
        round: u32,
        oracle: &mut F,
    ) -> Result<[QM31; 28], Error> {
        let mut values = [QM31::ZERO; 28];
        let mut sample = 0;
        while sample < 28 {
            point[round as usize] = QM31::from_cm31(CM31::from_m31(M31(sample as u32)));
            values[sample] = sample_sum(point, round, oracle)?;
            sample += 1;
        }
        Ok(values)
    }

    /// Sum over the Boolean suffix assignments, in ascending assignment order.
    fn sample_sum<F: FnMut(&[QM31; 10]) -> Result<QM31, Error>>(
        point: &mut [QM31; 10],
        round: u32,
        oracle: &mut F,
    ) -> Result<QM31, Error> {
        let remaining = 9 - round;
        let mut value = QM31::ZERO;
        let mut assignment = 0;
        while assignment < 1usize << remaining {
            set_suffix(point, round, remaining, assignment);
            value = value.add(oracle(point)?);
            assignment += 1;
        }
        Ok(value)
    }

    fn set_suffix(point: &mut [QM31; 10], round: u32, remaining: u32, assignment: usize) {
        let mut offset = 0u32;
        while offset < remaining {
            point[(round + 1 + offset) as usize] =
                if (assignment >> (remaining - 1 - offset)) & 1 == 0 { QM31::ZERO } else { QM31::ONE };
            offset += 1;
        }
    }

/// pv-rw-b-20261110: the pinned (4bb3b3f) bodies, kept verbatim under cfg(test)
/// so the rewritten bodies can be compared with them on random inputs.
#[cfg(test)]
mod lane_b_equivalence {
    use super::*;

    fn original_interpolate(values: &[QM31; 28]) -> [QM31; 28] {
        let mut out = [QM31::ZERO; 28];
        for i in 0..28 {
            let mut basis = [M31::ZERO; 28];
            basis[0] = M31::ONE;
            let mut degree = 0;
            let mut denominator = M31::ONE;
            for j in 0..28 {
                if i == j {
                    continue;
                }
                for k in (0..=degree + 1).rev() {
                    let shifted = if k == 0 { M31::ZERO } else { basis[k - 1] };
                    basis[k] = shifted.sub(basis[k].mul(M31(j as u32)));
                }
                degree += 1;
                denominator = denominator.mul(M31(i as u32).sub(M31(j as u32)));
            }
            let scale = values[i].mul_m31(denominator.inv());
            for k in 0..28 {
                out[k] = out[k].add(scale.mul_m31(basis[k]));
            }
        }
        out
    }

    fn original_prove_sumcheck<H: aspis_core::Digest32>(
        transcript: &mut SemanticTranscript<H>,
        output: &mut Vec<u8>,
        initial_claim: QM31,
        mut oracle: impl FnMut(&[QM31; 10]) -> Result<QM31, Error>,
    ) -> Result<([QM31; 10], QM31), Error> {
        let mut point = [QM31::ZERO; 10];
        let mut running = initial_claim;
        for round in 0..10 {
            let remaining = 9 - round;
            let mut values = [QM31::ZERO; 28];
            for (sample, value) in values.iter_mut().enumerate() {
                point[round] = QM31::from_cm31(CM31::from_m31(M31(sample as u32)));
                for assignment in 0..1usize << remaining {
                    for offset in 0..remaining {
                        point[round + 1 + offset] =
                            if (assignment >> (remaining - 1 - offset)) & 1 == 0 {
                                QM31::ZERO
                            } else {
                                QM31::ONE
                            };
                    }
                    *value = value.add(oracle(&point)?);
                }
            }
            let polynomial = original_interpolate(&values);
            if state_only_boundary_sum(&polynomial) != running {
                return Err(Error::Boundary { round });
            }
            let framed = wire::record(
                15 + round as u8,
                &wire::encode_values(polynomial.map(WideExact::from_qm31)),
            )?;
            point[round] = transcript.semantic(15 + round as u8, &framed)?;
            output.extend_from_slice(&framed);
            running = evaluate_state_only_polynomial(&polynomial, point[round]);
        }
        if oracle(&point)? != running {
            return Err(Error::Terminal);
        }
        Ok((point, running))
    }

    struct Rng(u64);
    impl Rng {
        fn m31(&mut self) -> M31 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            M31(((self.0 >> 33) % 0x7fff_ffff) as u32)
        }
        fn qm31(&mut self) -> QM31 {
            QM31 { c0: CM31::new(self.m31(), self.m31()), c1: CM31::new(self.m31(), self.m31()) }
        }
    }

    #[derive(Clone, Copy)]
    struct TestDigest;
    impl aspis_core::Digest32 for TestDigest {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
            // Deterministic non-cryptographic mixing, test only.
            let mut h = [0u8; 32];
            let mut acc = 0xcbf2_9ce4_8422_2325u64;
            for part in parts {
                for &b in *part {
                    acc = (acc ^ b as u64).wrapping_mul(0x100_0000_01b3);
                }
                acc = acc.rotate_left(17) ^ part.len() as u64;
            }
            for (i, c) in h.chunks_mut(8).enumerate() {
                acc = acc.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(i as u64);
                c.copy_from_slice(&acc.to_le_bytes());
            }
            h
        }
    }

    #[test]
    fn interpolate_matches_the_pinned_body() {
        let mut rng = Rng(0x5eed_0001);
        for _ in 0..64 {
            let values: [QM31; 28] = core::array::from_fn(|_| rng.qm31());
            assert_eq!(interpolate(&values), original_interpolate(&values));
        }
        let zero = [QM31::ZERO; 28];
        assert_eq!(interpolate(&zero), original_interpolate(&zero));
    }

    /// Oracle: an affine function of the point plus a degree-2 term in two
    /// coordinates, so every round polynomial has degree <= 2 and the honest
    /// claim passes every boundary check; `fail_at` makes call number k fail.
    fn affine_oracle(c: [QM31; 12], calls: &core::cell::Cell<usize>, fail_at: Option<usize>)
        -> impl FnMut(&[QM31; 10]) -> Result<QM31, Error> + '_ {
        move |p: &[QM31; 10]| {
            let k = calls.get();
            calls.set(k + 1);
            if fail_at == Some(k) {
                return Err(Error::Terminal);
            }
            let mut v = c[10];
            for i in 0..10 {
                v = v.add(c[i].mul(p[i]));
            }
            Ok(v.add(c[11].mul(p[2]).mul(p[7])))
        }
    }

    fn cube_sum(c: [QM31; 12]) -> QM31 {
        let calls = core::cell::Cell::new(0);
        let mut f = affine_oracle(c, &calls, None);
        let mut s = QM31::ZERO;
        for a in 0..1usize << 10 {
            let p: [QM31; 10] = core::array::from_fn(|i| if (a >> i) & 1 == 1 { QM31::ONE } else { QM31::ZERO });
            s = s.add(f(&p).unwrap());
        }
        s
    }

    fn run_pair(c: [QM31; 12], claim: QM31, fail_at: Option<usize>) {
        let root = [7u8; 32];
        let mut t_new = SemanticTranscript::new(TestDigest, b"public", &root).unwrap();
        let mut t_old = SemanticTranscript::new(TestDigest, b"public", &root).unwrap();
        // Advance both transcripts to row 15 identically (rows 0..14 precede the sumcheck).
        for row in 0..15u8 {
            let size = wire::row_shape(row).unwrap().1;
            let framed = wire::record(row, &alloc::vec![0; size]).unwrap();
            assert_eq!(t_new.semantic(row, &framed).unwrap(), t_old.semantic(row, &framed).unwrap());
        }
        let mut o_new = alloc::vec![1u8, 2, 3];
        let mut o_old = o_new.clone();
        let calls_new = core::cell::Cell::new(0);
        let calls_old = core::cell::Cell::new(0);
        let r_new = prove_sumcheck(&mut t_new, &mut o_new, claim, affine_oracle(c, &calls_new, fail_at));
        let r_old = original_prove_sumcheck(&mut t_old, &mut o_old, claim, affine_oracle(c, &calls_old, fail_at));
        assert_eq!(r_new, r_old);
        assert_eq!(o_new, o_old);
        assert_eq!(t_new.state(), t_old.state());
        assert_eq!(t_new.next_row(), t_old.next_row());
        assert_eq!(calls_new.get(), calls_old.get(), "same oracle call count");
    }

    #[test]
    fn prove_sumcheck_matches_the_pinned_body() {
        let mut rng = Rng(0x5eed_0002);
        for trial in 0..6 {
            let c: [QM31; 12] = core::array::from_fn(|_| rng.qm31());
            let claim = cube_sum(c);
            // honest claim: the full run succeeds
            run_pair(c, claim, None);
            // wrong claim: Boundary at round 0
            run_pair(c, claim.add(QM31::ONE), None);
            // oracle failure at several call positions (first call, mid-round, last round, terminal)
            let total = 28 * ((1usize << 10) - 1) + 1;
            for k in [0usize, 1, 513 + trial, 28 * 512 + 7, total - 2, total - 1] {
                run_pair(c, claim, Some(k));
            }
        }
    }
}

/// pv-r3a: `sample_sum` and `set_suffix` against their bodies at 4e8dec876c7, kept verbatim (the two shift
/// amounts were `usize`; evidence/pv-aspis-r3a-20261114/notes/07-shift-amounts.md). The whole-function test
/// `lane_b_equivalence::prove_sumcheck_matches_the_pinned_body` also runs through both.
#[cfg(test)]
mod pv_r3a_shift_pinned {
    use super::*;
    fn sample_sum_pinned<F: FnMut(&[QM31; 10]) -> Result<QM31, Error>>(
        point: &mut [QM31; 10],
        round: usize,
        oracle: &mut F,
    ) -> Result<QM31, Error> {
        let remaining = 9 - round;
        let mut value = QM31::ZERO;
        let mut assignment = 0;
        while assignment < 1usize << remaining {
            set_suffix_pinned(point, round, remaining, assignment);
            value = value.add(oracle(point)?);
            assignment += 1;
        }
        Ok(value)
    }
    fn set_suffix_pinned(point: &mut [QM31; 10], round: usize, remaining: usize, assignment: usize) {
        let mut offset = 0;
        while offset < remaining {
            point[round + 1 + offset] =
                if (assignment >> (remaining - 1 - offset)) & 1 == 0 { QM31::ZERO } else { QM31::ONE };
            offset += 1;
        }
    }
    // The base bodies take the round as a `usize`; the new ones take the same number as a `u32`.
    fn seed_point(tag: u32) -> [QM31; 10] {
        core::array::from_fn(|i| QM31::from_cm31(CM31::from_m31(M31(1000 * tag + 7 * i as u32 + 3))))
    }
    #[test]
    fn set_suffix_matches_pinned() {
        for round in 0..10usize {
            let remaining = 9 - round;
            for assignment in (0..1usize << remaining).chain([1usize << remaining, usize::MAX, usize::MAX - 5]) {
                let mut a = seed_point(round as u32);
                let mut b = a;
                set_suffix(&mut a, round as u32, remaining as u32, assignment);
                set_suffix_pinned(&mut b, round, remaining, assignment);
                assert_eq!(a, b, "round {round} assignment {assignment}");
            }
        }
    }
    #[test]
    fn sample_sum_matches_pinned() {
        for round in 0..10usize {
            let total = 1usize << (9 - round);
            for fail_at in [None, Some(0usize), Some(1), Some(total / 2), Some(total - 1), Some(total)] {
                let run = |pinned: bool| {
                    let mut calls = 0usize;
                    let mut seen = QM31::ZERO;
                    let mut oracle = |p: &[QM31; 10]| {
                        let at = calls;
                        calls += 1;
                        if Some(at) == fail_at {
                            return Err(Error::Terminal);
                        }
                        // A value that depends on every coordinate and on the call position.
                        let mut v = QM31::from_cm31(CM31::from_m31(M31(at as u32 + 1)));
                        for (i, x) in p.iter().enumerate() {
                            v = v.add(x.mul_m31(M31(3 * i as u32 + 2)));
                        }
                        seen = seen.add(v.mul(v));
                        Ok(v)
                    };
                    let mut point = seed_point(round as u32 + 20);
                    let r = if pinned { sample_sum_pinned(&mut point, round, &mut oracle) } else { sample_sum(&mut point, round as u32, &mut oracle) };
                    (r, point, calls, seen)
                };
                assert_eq!(run(false), run(true), "round {round} fail_at {fail_at:?}");
            }
        }
    }
}

#[cfg(test)]
mod pv_testgaps_20261115 {
    use super::*;
fn sample_sum_pin<F: FnMut(&[QM31; 10]) -> Result<QM31, Error>>(
        point: &mut [QM31; 10],
        round: usize,
        oracle: &mut F,
    ) -> Result<QM31, Error> {
        let remaining = 9 - round;
        let mut value = QM31::ZERO;
        let mut assignment = 0;
        while assignment < 1usize << remaining {
            set_suffix_pin(point, round, remaining, assignment);
            value = value.add(oracle(point)?);
            assignment += 1;
        }
        Ok(value)
    }
fn set_suffix_pin(point: &mut [QM31; 10], round: usize, remaining: usize, assignment: usize) {
        let mut offset = 0;
        while offset < remaining {
            point[round + 1 + offset] =
                if (assignment >> (remaining - 1 - offset)) & 1 == 0 { QM31::ZERO } else { QM31::ONE };
            offset += 1;
        }
    }
    use alloc::string::{String,ToString};
    fn outcome<T>(f: impl FnOnce()->T) -> Result<T,String> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|p|{
            if let Some(s)=p.downcast_ref::<String>() {s.clone()} else {p.downcast_ref::<&str>().unwrap().to_string()}
        })
    }
    fn seed_point() -> [QM31; 10] {
        core::array::from_fn(|i| QM31::from_cm31(CM31::from_m31(M31(17 + i as u32))))
    }

    #[test]
    fn suffix_caller_domain_and_difference_record() {
        // prove_sumcheck -> prove_round -> round_values -> sample_sum:
        // callers pass round <= 9, remaining = 9 - round, assignment < 2^remaining.
        for round in 0..=9 {
            let remaining = 9 - round;
            for assignment in 0..1usize << remaining {
                let mut a = seed_point();
                let mut b = a;
                set_suffix(&mut a, round, remaining, assignment);
                set_suffix_pin(&mut b, round as usize, remaining as usize, assignment);
                assert_eq!(a, b, "round {round} assignment {assignment}");
            }
        }
        for round in core::iter::once(10).chain(31..=64) {
            for remaining in [0, 1, 9, 10, 31, 32, 63, 64, 65, u32::MAX] {
                for assignment in [0, 1, usize::MAX] {
                    let mut a = seed_point();
                    let mut b = a;
                    let got = outcome(|| set_suffix(&mut a, round, remaining, assignment));
                    let old = outcome(|| set_suffix_pin(&mut b, round as usize, remaining as usize, assignment));
                    assert_eq!(got, old, "round {round} remaining {remaining} assignment {assignment}");
                    assert_eq!(a, b);
                }
            }
        }
        // Accepted out-of-domain difference: keep the observed panic/return record.
        for assignment in [0, 1, usize::MAX] {
            let initial = seed_point();
            let mut a = initial;
            let mut b = initial;
            let got = outcome(|| set_suffix(&mut a, u32::MAX, 1, assignment));
            let old = outcome(|| set_suffix_pin(&mut b, u32::MAX as usize, 1, assignment));
            assert_eq!(old, Err("index out of bounds: the len is 10 but the index is 4294967296".to_string()));
            assert_eq!(b, initial);
            #[cfg(debug_assertions)]
            {
                assert_eq!(got, Err("attempt to add with overflow".to_string()));
                assert_eq!(a, initial);
            }
            #[cfg(not(debug_assertions))]
            {
                assert_eq!(got, Ok(()));
                let mut expected = initial;
                expected[0] = if assignment & 1 == 0 { QM31::ZERO } else { QM31::ONE };
                assert_eq!(a, expected);
            }
        }
    }

    #[test]
    fn sample_sum_caller_domain_and_difference_record() {
        for round in 0..=9 {
            let total = 1usize << (9 - round);
            for sample in 0..28 {
                for fail_at in [None, Some(0), Some(total / 2), Some(total - 1)] {
                    let run = |pinned| {
                        let mut point = seed_point();
                        point[round as usize] = QM31::from_cm31(CM31::from_m31(M31(sample)));
                        let mut queries = Vec::new();
                        let mut oracle = |p: &[QM31; 10]| {
                            let at = queries.len();
                            queries.push(*p);
                            if Some(at) == fail_at { return Err(Error::Terminal); }
                            Ok(p.iter().fold(QM31::ZERO, |sum, x| sum.add(*x)))
                        };
                        let result = if pinned {
                            sample_sum_pin(&mut point, round as usize, &mut oracle)
                        } else {
                            sample_sum(&mut point, round, &mut oracle)
                        };
                        (result, point, queries)
                    };
                    let got = run(false);
                    assert_eq!(got, run(true), "round {round} sample {sample} fail_at {fail_at:?}");
                    assert_eq!(got.2.len(), fail_at.map_or(total, |at| at + 1));
                }
            }
        }
        for round in core::iter::once(10).chain(31..=64) {
            let run = |pinned| {
                let mut point = seed_point();
                let mut calls = 0;
                let mut oracle = |_: &[QM31; 10]| { calls += 1; Err(Error::Terminal) };
                let result = outcome(|| if pinned {
                    sample_sum_pin(&mut point, round as usize, &mut oracle)
                } else {
                    sample_sum(&mut point, round, &mut oracle)
                });
                (result, point, calls)
            };
            assert_eq!(run(false), run(true), "round {round}");
        }
        let initial = seed_point();
        let mut a = initial;
        let mut b = initial;
        let mut new_calls = 0;
        let mut old_calls = 0;
        let got = outcome(|| sample_sum(&mut a, u32::MAX, &mut |_| {
            new_calls += 1;
            Err(Error::Terminal)
        }));
        let old = outcome(|| sample_sum_pin(&mut b, u32::MAX as usize, &mut |_| {
            old_calls += 1;
            Err(Error::Terminal)
        }));
        assert_eq!(old_calls, 0);
        assert_eq!(b, initial);
        #[cfg(debug_assertions)]
        {
            assert_eq!(got, Err("attempt to subtract with overflow".to_string()));
            assert_eq!(old, Err("attempt to subtract with overflow".to_string()));
            assert_eq!(new_calls, 0);
            assert_eq!(a, initial);
        }
        #[cfg(not(debug_assertions))]
        {
            assert_eq!(got, Ok(Err(Error::Terminal)));
            assert_eq!(old, Err("index out of bounds: the len is 10 but the index is 4294967296".to_string()));
            assert_eq!(new_calls, 1);
            assert_eq!(a, [QM31::ZERO; 10]);
        }
    }
}
