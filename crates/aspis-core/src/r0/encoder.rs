//! SPEC §§3–4: direct evaluators of natural-coefficient messages.

use super::{
    basis,
    domain::{self, FibreIndex, InitialIndex, Point},
    CodeField, FinalMessage, Message,
};

/// SPEC §3: evaluations of (p0_q,p1_q) at x in O(512) field operations.
pub fn eval_pair<E: CodeField>(q: &Message<E>, x: E) -> (E, E) {
    let basis = basis::values::<E, 512>(x);
    let mut p0 = E::ZERO;
    let mut p1 = E::ZERO;
    let mut k = 0usize; while k < 512 { // pv-aspis-r2s: counted loop in place of `q.chunks_exact(2).zip(basis)`
        p0 = p0.add(q[2 * k].mul(basis[k]));
        p1 = p1.add(q[2 * k + 1].mul(basis[k])); k += 1;
    }
    (p0, p1)
}
pub fn p0_q<E: CodeField>(q: &Message<E>, x: E) -> E {
    eval_pair(q, x).0
}
pub fn p1_q<E: CodeField>(q: &Message<E>, x: E) -> E {
    eval_pair(q, x).1
}

/// SPEC §3: evalMessage(q,(x,y))=p0_q(x)+y*p1_q(x), including OOD.
pub fn eval_message<E: CodeField>(q: &Message<E>, z: Point<E>) -> E {
    let (p0, p1) = eval_pair(q, z.x);
    p0.add(z.y.mul(p1))
}
/// SPEC §3: Enc(q)[i]; a word is represented by its pointwise evaluator.
pub fn exact_initial_encoder<E: CodeField>(q: &Message<E>, i: InitialIndex) -> E {
    eval_message(q, domain::stored_point(i))
}
/// SPEC §4: Σ_d F[d]*N_d(line_node(u)), with 256 natural coefficients.
pub fn exact_final_encoder<E: CodeField>(q: &FinalMessage<E>, u: FibreIndex) -> E {
    q.iter()
        .zip(basis::values::<E, 256>(domain::line_node(u)))
        .fold(E::ZERO, |sum, (&coefficient, n)| {
            sum.add(coefficient.mul(n))
        })
}

/// pv-aspis-r3c: `eval_pair` against its body at 4e8dec876c7 (`q.chunks_exact(2).zip(basis)`).
#[cfg(test)]
mod pv_aspis_r3c_eval_pair {
    use super::*;
    use crate::field::{WideExact, CM31, M31, P, QM31};

    fn eval_pair_pinned<E: CodeField>(q: &Message<E>, x: E) -> (E, E) {
        let basis = basis::values::<E, 512>(x);
        let mut p0 = E::ZERO;
        let mut p1 = E::ZERO;
        for (pair, n) in q.chunks_exact(2).zip(basis) {
            p0 = p0.add(pair[0].mul(n));
            p1 = p1.add(pair[1].mul(n));
        }
        (p0, p1)
    }

    #[test]
    fn pv_aspis_r3c_eval_pair_matches_pinned() {
        let mut state = 0x243f_6a88_85a3_08d3u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % u64::from(P)) as u32
        };
        for case in 0..12 {
            let edge = |v: u32| match case { 0 => 0, 1 => 1, 2 => P - 1, _ => v };
            let q: Message<M31> = core::array::from_fn(|_| M31(edge(next())));
            let x = M31(edge(next()));
            assert!(eval_pair(&q, x) == eval_pair_pinned(&q, x), "M31 {case}");
            let q: Message<QM31> = core::array::from_fn(|_| QM31 {
                c0: CM31::new(M31(edge(next())), M31(next())),
                c1: CM31::new(M31(next()), M31(edge(next()))),
            });
            let x = q[3];
            assert!(eval_pair(&q, x) == eval_pair_pinned(&q, x), "QM31 {case}");
            let q: Message<WideExact> = core::array::from_fn(|_| {
                WideExact::from_limbs(core::array::from_fn(|_| edge(next()))).unwrap()
            });
            let x = q[5];
            assert!(eval_pair(&q, x) == eval_pair_pinned(&q, x), "WideExact {case}");
        }
    }
}

/// Body of `eval_pair` at 6eccfb5dfa2, kept only for the differential test of
/// the pv-aspis-r2s rewrite.
#[cfg(test)]
mod pv_aspis_r2s_tests {
    use super::*;
    use crate::field::{WideExact, CM31, M31, P, QM31};

    fn eval_pair_old<E: CodeField>(q: &Message<E>, x: E) -> (E, E) {
        let basis = basis::values::<E, 512>(x);
        let mut p0 = E::ZERO;
        let mut p1 = E::ZERO;
        for (pair, n) in q.chunks_exact(2).zip(basis) {
            p0 = p0.add(pair[0].mul(n));
            p1 = p1.add(pair[1].mul(n));
        }
        (p0, p1)
    }

    #[test]
    fn pv_aspis_r2s_eval_pair_matches_old_body() {
        let mut state = 0x243f_6a88_85a3_08d3u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % u64::from(P)) as u32
        };
        for _ in 0..8 {
            let q: Message<M31> = core::array::from_fn(|_| M31(next()));
            let x = M31(next());
            assert!(eval_pair(&q, x) == eval_pair_old(&q, x));
            let q: Message<QM31> = core::array::from_fn(|_| QM31 {
                c0: CM31::new(M31(next()), M31(next())),
                c1: CM31::new(M31(next()), M31(next())),
            });
            let x = q[3];
            assert!(eval_pair(&q, x) == eval_pair_old(&q, x));
            let q: Message<WideExact> = core::array::from_fn(|_| {
                WideExact::from_limbs(core::array::from_fn(|_| next())).unwrap()
            });
            let x = q[5];
            assert!(eval_pair(&q, x) == eval_pair_old(&q, x));
        }
    }
}
