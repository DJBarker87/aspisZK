//! Fixed-challenge F-linear rank probe and prover guard for native quintic F masking.
//!
//! Verifies:
//! 1. Unconditional round-and-terminal F-rank of the 280-entry single-column F mask D:
//!    rank_F(R) = 271, rank_F(T_mask) = 1, rank_F([R; T_mask]) = 271 (conditioned dim 270).
//! 2. Joint (H, D) opening-map F-rank (296 x 2048 over F):
//!    r[1] == r[0] + 1 && r[2] == r[1] (mask freedom 279, conditioned round dim 270,
//!    and full compensation of all 214 active copy rows of H by spare entries).
//! 3. Single-column O_D and O_H opening-map F-ranks (221 x 1024 over F).

use alloc::{vec, vec::Vec};
use aspis_core::field::quintic::Quintic as F;
use aspis_core::field::M31;
use aspis_core::r0::domain::FibreIndex;
use aspis_core::Digest32;
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use crate::f5_format::COLS;
use crate::f5_verify::PreparedF5;
use crate::f5_weights::{powers_f, PointWeightsF5};
use crate::fast_domain::line_node;
use crate::verifier::Error;
use crate::weights::{PERM, QUARTER};

pub fn selected(j: usize) -> bool {
    ((64..320).contains(&j) || j >= 960) && j % 16 < 14
}

pub fn hiding_rank_f5(r: [usize; 3]) -> bool {
    r[1] == r[0] + 1 && r[2] == r[1]
}

fn basis_m31(mut x: M31) -> Vec<M31> {
    let mut v = vec![M31::ONE];
    for _ in 0..8 {
        for j in 0..v.len() {
            v.push(v[j].mul(x));
        }
        x = x.mul(x).double().sub(M31::ONE);
    }
    v
}

pub fn fold_f5(q: &[F], alpha: F, dual: bool) -> Vec<F> {
    let count = q.len() / 4;
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let at = 4 * i;
        let val = if dual {
            q[at]
                .add(alpha.mul(q[at + 3].add(alpha.mul(q[at + 2].add(alpha.mul(q[at + 1]))))))
                .mul_m31(QUARTER)
        } else {
            q[at].add(alpha.mul(q[at + 1].add(alpha.mul(q[at + 2].add(alpha.mul(q[at + 3]))))))
        };
        out.push(val);
    }
    out
}

fn eliminate_groups_f5(mut m: Vec<Vec<F>>, classes: &[u8], num_groups: usize) -> Vec<usize> {
    let cols = classes.len();
    let mut rank = 0usize;
    let mut out = vec![0usize; num_groups];
    let mut nonzero_cols = Vec::with_capacity(cols);
    for group in 0..num_groups {
        for j in 0..cols {
            if classes[j] as usize != group {
                continue;
            }
            let Some(i) = (rank..m.len()).find(|&i| m[i][j] != F::ZERO) else {
                continue;
            };
            m.swap(i, rank);
            let (top, rest) = m.split_at_mut(rank + 1);
            let p = &mut top[rank];
            let inv = p[j].try_inv().unwrap();
            nonzero_cols.clear();
            for k in 0..cols {
                if p[k] != F::ZERO {
                    p[k] = p[k].mul(inv);
                    nonzero_cols.push(k);
                }
            }
            for row in rest {
                let x = row[j];
                if x == F::ZERO {
                    continue;
                }
                for &k in &nonzero_cols {
                    row[k] = row[k].sub(x.mul(p[k]));
                }
            }
            rank += 1;
        }
        out[group] = rank;
    }
    out
}

fn dense_rank_f5(m: Vec<Vec<F>>) -> usize {
    let cols = m[0].len();
    let classes = vec![0u8; cols];
    eliminate_groups_f5(m, &classes, 1)[0]
}

fn individual_hd(m: &mut Vec<Vec<F>>, row: &[F]) {
    let mut h = vec![F::ZERO; 2048];
    h[0..1024].copy_from_slice(row);
    m.push(h);
    let mut d = vec![F::ZERO; 2048];
    d[1024..2048].copy_from_slice(row);
    m.push(d);
}

fn batched_hd(m: &mut Vec<Vec<F>>, row: &[F], gamma: F) {
    let mut v = Vec::with_capacity(2048);
    v.extend_from_slice(row);
    for &x in row {
        v.push(x.mul(gamma));
    }
    m.push(v);
}

fn build_single_rows_f5(
    w: &PointWeightsF5,
    weights: &[F],
    alpha: [F; 2],
    queries: &[u32],
) -> (Vec<Vec<F>>, Vec<Vec<F>>) {
    assert_eq!(queries.len(), 17);
    let a = powers_f::<4>(alpha[0]);
    let b = powers_f::<4>(alpha[1]);
    let mut indiv = Vec::with_capacity(7 + 68);
    let mut batch = Vec::with_capacity(64 + 68 + 14);
    for k in 0..7 {
        indiv.push((0..1024).map(|j| w.raw(k, j)).collect());
    }
    for block in 0..64 {
        let mut row = vec![F::ZERO; 1024];
        for s in 0..16 {
            row[16 * block + s] = a[s % 4].mul(b[s / 4]);
        }
        batch.push(row);
    }
    for &u in queries {
        let base = basis_m31(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            let mut row = vec![F::ZERO; 1024];
            for j in 0..256 {
                row[4 * j + s] = F::from_m31(base[j]);
            }
            indiv.push(row);
            let mut row = vec![F::ZERO; 1024];
            for j in 0..64 {
                for t in 0..4 {
                    row[16 * j + 4 * s + t] = a[t].mul_m31(base[4 * j]);
                }
            }
            batch.push(row);
        }
    }
    let next = fold_f5(weights, alpha[0], true);
    for r in 0..7 {
        let mut first = vec![F::ZERO; 1024];
        let mut second = vec![F::ZERO; 1024];
        for j in 0..1024 {
            for t in 0..4 {
                if j % 4 + PERM[t] == r {
                    first[j] = weights[j / 4 * 4 + t];
                }
                if j / 4 % 4 + PERM[t] == r {
                    second[j] = a[j % 4].mul(next[j / 16 * 4 + t]);
                }
            }
        }
        batch.push(first);
        batch.push(second);
    }
    (indiv, batch)
}

/// Joint (H, D) F-linear opening-map rank on spare S (1,554), selected D mask H_sel (280),
/// and active H copy rows C_H (214). Guard passes iff r[1] == r[0] + 1 && r[2] == r[1].
pub fn ranks_joint_f5(
    w: &PointWeightsF5,
    weights: &[F],
    gamma: F,
    alpha: [F; 2],
    queries: &[u32],
) -> [usize; 3] {
    let active = |j: usize| w.raw(0, j) == F::ZERO;
    assert_eq!((0..1024).filter(|&j| active(j)).count(), 214);
    assert_eq!((0..1024).filter(|&j| selected(j)).count(), 280);
    assert!((0..1024).all(|j| !selected(j) || !active(j)));

    let (indiv, batch) = build_single_rows_f5(w, weights, alpha, queries);
    let mut m = Vec::with_capacity(2 * indiv.len() + batch.len());
    for row in &indiv {
        individual_hd(&mut m, row);
    }
    for row in &batch {
        batched_hd(&mut m, row, gamma);
    }
    assert_eq!(m.len(), 296);

    let classes: Vec<u8> = (0..2048)
        .map(|j| {
            if j < 1024 {
                if active(j) { 2 } else { 0 }
            } else if selected(j - 1024) {
                1
            } else {
                0
            }
        })
        .collect();
    let res = eliminate_groups_f5(m, &classes, 3);
    [res[0], res[1], res[2]]
}

/// Separate single-column F-linear opening-map ranks for D (221 x 1024) and H (221 x 1024).
pub fn ranks_single_f5(
    w: &PointWeightsF5,
    weights: &[F],
    alpha: [F; 2],
    queries: &[u32],
) -> ([usize; 2], [usize; 2]) {
    let active = |j: usize| w.raw(0, j) == F::ZERO;
    let (indiv, batch) = build_single_rows_f5(w, weights, alpha, queries);
    let mut rows = Vec::with_capacity(indiv.len() + batch.len());
    rows.extend(indiv);
    rows.extend(batch);
    assert_eq!(rows.len(), 221);

    let cls_d: Vec<u8> = (0..1024).map(|j| if selected(j) { 1 } else { 0 }).collect();
    let cls_h: Vec<u8> = (0..1024).map(|j| if active(j) { 1 } else { 0 }).collect();
    let rd = eliminate_groups_f5(rows.clone(), &cls_d, 2);
    let rh = eliminate_groups_f5(rows, &cls_h, 2);
    ([rd[0], rd[1]], [rh[0], rh[1]])
}

/// Direct F-linear check of the 280-column additive mask round map R and terminal map T_mask = D(alpha).
/// Must return [271, 1, 271] (conditioned dim 270) unconditionally for every alpha in F^10.
pub fn round_ranks_f5(alpha: &[F; 10]) -> [usize; 3] {
    let coefficient = |i: usize, j: usize, r: usize, k: usize| -> F {
        if i < r {
            if k == 0 {
                alpha[i].pow(j as u64).mul_m31(M31(1 << (9 - r)))
            } else {
                F::ZERO
            }
        } else if i == r {
            if j == k {
                F::from_m31(M31(1 << (9 - r)))
            } else {
                F::ZERO
            }
        } else if k == 0 {
            F::from_m31(M31((if j == 0 { 2 } else { 1 }) * (1 << (8 - r))))
        } else {
            F::ZERO
        }
    };
    let mut rounds: Vec<Vec<F>> = Vec::with_capacity(281);
    rounds.push(
        (0..280)
            .map(|j| F::from_m31(M31(512 * if j % 28 == 0 { 2 } else { 1 })))
            .collect(),
    );
    for r in 0..10 {
        for k in 0..28 {
            rounds.push(
                (0..280)
                    .map(|j| coefficient(j / 28, j % 28, r, k))
                    .collect(),
            );
        }
    }
    let terminal: Vec<Vec<F>> = vec![(0..280)
        .map(|j| alpha[j / 28].pow((j % 28) as u64))
        .collect()];
    let r = dense_rank_f5(rounds.clone());
    let f = dense_rank_f5(terminal.clone());
    rounds.extend(terminal);
    [r, f, dense_rank_f5(rounds)]
}

pub fn check_proof_guard_f5<H: Digest32>(
    public: Public<'_>,
    proof: &[u8],
    hash: H,
) -> Result<[usize; 3], Error> {
    let mut g = [F::ZERO; COLS];
    let p = PreparedF5::from_proof(public, proof, hash, &mut g)?;
    let w = PointWeightsF5::new(*p.point_alpha, &p.z)?;
    let r = ranks_joint_f5(&w, &w.materialize(p.kappa), p.gamma, p.alpha, &p.queries);
    if hiding_rank_f5(r) {
        Ok(r)
    } else {
        Err(Error::Rejected)
    }
}
