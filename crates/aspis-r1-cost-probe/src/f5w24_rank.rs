//! Fixed-challenge F-linear rank probe and prover guard for Hybrid (F, G) masking.
//!
//! Because H1, H2, and D are committed over F while opening batching (g[27..30]) and
//! fold challenges (alpha0, alpha1) lie in G = F[Y]/(Y^2 + 1), each G-valued batched
//! observation splits into two F-linear equations (lo and hi coordinates) on the
//! 3,072 F-coordinates of (H1, H2, D).
//!
//! Verifies:
//! 1. Unconditional round-and-terminal F-rank of the 280-entry single-column F mask D:
//!    [271, 1, 271].
//! 2. Cumulative ranks on spare D, selected D, inactive helpers and active helpers.
//!    The two helper multipliers must also be independent over F.
//! 3. Per-column M31 trace guard across all 27 base columns (27 x 119).

use alloc::{vec, vec::Vec};
use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::Quintic as F;
use aspis_core::field::M31;
use aspis_core::r0::domain::FibreIndex;
use aspis_core::r0::CodeField;
use aspis_core::Digest32;
use aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24;
use crate::f5w24_format::{COLS, QUERIES};
use crate::f5w24_verify::PreparedF5W24;
use crate::f5w24_weights::{powers_g, PointWeightsF5W24};
use crate::fast_domain::line_node;
use crate::verifier::Error;
use crate::weights::{PERM, QUARTER};

pub fn selected(j: usize) -> bool {
    ((64..320).contains(&j) || j >= 960) && j % 16 < 14
}

pub fn hiding_rank_f5(r: [usize; 4], a: G, b: G) -> bool {
    a.lo.mul(b.hi) != a.hi.mul(b.lo) && r[1] == r[0] + 1 && r[3] == r[2]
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

pub fn fold_g(q: &[G], alpha: G, dual: bool) -> Vec<G> {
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

pub fn fold_f_to_g_dual(q: &[F], alpha: G) -> Vec<G> {
    let count = q.len() / 4;
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let at = 4 * i;
        let t1 = alpha.mul_f(q[at + 1]).add_f(q[at + 2]);
        let t2 = alpha.mul(t1).add_f(q[at + 3]);
        let val = alpha.mul(t2).add_f(q[at]).mul_m31(QUARTER);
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

fn eliminate_groups_flat_f5(
    m: &mut [F],
    rows: usize,
    cols: usize,
    classes: &[u8],
    num_groups: usize,
) -> Vec<usize> {
    let mut rank = 0usize;
    let mut out = vec![0usize; num_groups];
    let mut nonzero_cols = Vec::with_capacity(cols);
    for group in 0..num_groups {
        for j in 0..cols {
            if classes[j] as usize != group {
                continue;
            }
            rank = pivot_f5(m, rows, cols, j, rank, &mut nonzero_cols);
        }
        out[group] = rank;
    }
    out
}

/// At 21 queries the matrix has 600 rows and 3,072 columns.
/// Group sizes in elimination order are 744, 280, 1,622 and 426.
pub fn ranks_joint_g(
    w: &PointWeightsF5W24,
    relation_weights: &[F],
    g_ext: [G; 3], // [g[27] (H1), g[28] (H2), g[29] (D)]
    alpha: [G; 2],
    queries: &[u32],
) -> [usize; 4] {
    assert!(queries.len() == QUERIES);
    let mut active = [false; 1024];
    let mut na = 0;
    let mut ns = 0;
    for j in 0..1024 {
        active[j] = w.raw(0, j) == F::ZERO;
        if active[j] { na += 1; }
        if selected(j) { ns += 1; }
    }
    assert!(na == 213 && ns == 280);
    for j in 0..1024 { assert!(!selected(j) || !active[j]); }

    const ROWS: usize = 180 + 20 * QUERIES;
    const NCOLS: usize = 3072;
    let mut m = vec![F::ZERO; ROWS * NCOLS];
    let mut row_idx = 0usize;

    fn push_indiv(m: &mut [F], row_idx: &mut usize, buf: &[F; 1024]) {
        m[*row_idx * NCOLS..*row_idx * NCOLS + 1024].copy_from_slice(buf);
        *row_idx += 1;
        m[*row_idx * NCOLS + 1024..*row_idx * NCOLS + 2048].copy_from_slice(buf);
        *row_idx += 1;
        m[*row_idx * NCOLS + 2048..*row_idx * NCOLS + 3072].copy_from_slice(buf);
        *row_idx += 1;
    }
    fn push_batch_g(m: &mut [F], row_idx: &mut usize, buf: &[G; 1024], g_ext: [G; 3]) {
        let base_lo = *row_idx * NCOLS;
        let base_hi = (*row_idx + 1) * NCOLS;
        for j in 0..1024 {
            let x = buf[j];
            if x != G::ZERO {
                let c0 = x.mul(g_ext[0]);
                let c1 = x.mul(g_ext[1]);
                let c2 = x.mul(g_ext[2]);
                m[base_lo + j] = c0.lo;
                m[base_lo + 1024 + j] = c1.lo;
                m[base_lo + 2048 + j] = c2.lo;
                m[base_hi + j] = c0.hi;
                m[base_hi + 1024 + j] = c1.hi;
                m[base_hi + 2048 + j] = c2.hi;
            }
        }
        *row_idx += 2;
    }
    fn push_batch_f(m: &mut [F], row_idx: &mut usize, buf: &[F; 1024], g_ext: [G; 3]) {
        let base_lo = *row_idx * NCOLS;
        let base_hi = (*row_idx + 1) * NCOLS;
        for j in 0..1024 {
            let x = buf[j];
            if x != F::ZERO {
                let c0 = g_ext[0].mul_f(x);
                let c1 = g_ext[1].mul_f(x);
                let c2 = g_ext[2].mul_f(x);
                m[base_lo + j] = c0.lo;
                m[base_lo + 1024 + j] = c1.lo;
                m[base_lo + 2048 + j] = c2.lo;
                m[base_hi + j] = c0.hi;
                m[base_hi + 1024 + j] = c1.hi;
                m[base_hi + 2048 + j] = c2.hi;
            }
        }
        *row_idx += 2;
    }

    let mut buf_f = [F::ZERO; 1024];
    let mut buf_g = [G::ZERO; 1024];
    let a = powers_g::<4>(alpha[0]);
    let b = powers_g::<4>(alpha[1]);

    // 1. 8 individual point-weight rows (24 F-rows)
    for k in 0..8 {
        for j in 0..1024 {
            buf_f[j] = w.raw(k, j);
        }
        push_indiv(&mut m, &mut row_idx, &buf_f);
    }
    // 2. 84 individual query fibre rows (252 F-rows)
    for qi in 0..queries.len() {
        let u = queries[qi];
        let base = basis_m31(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            buf_f.fill(F::ZERO);
            for j in 0..256 {
                buf_f[4 * j + s] = F::from_m31(base[j]);
            }
            push_indiv(&mut m, &mut row_idx, &buf_f);
        }
    }
    // 3. 64 batched final-message rows in G (128 F-rows)
    for block in 0..64 {
        buf_g.fill(G::ZERO);
        for s in 0..16 {
            buf_g[16 * block + s] = a[s % 4].mul(b[s / 4]);
        }
        push_batch_g(&mut m, &mut row_idx, &buf_g, g_ext);
    }
    // 4. 84 batched folded-query rows in G (168 F-rows)
    for qi in 0..queries.len() {
        let u = queries[qi];
        let base = basis_m31(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            buf_g.fill(G::ZERO);
            for j in 0..64 {
                for t in 0..4 {
                    buf_g[16 * j + 4 * s + t] = a[t].mul_m31(base[4 * j]);
                }
            }
            push_batch_g(&mut m, &mut row_idx, &buf_g, g_ext);
        }
    }
    // 5. 14 batched fold-relation rows in G (28 F-rows)
    let next = fold_f_to_g_dual(relation_weights, alpha[0]);
    for r in 0..7 {
        buf_f.fill(F::ZERO);
        for j in 0..1024 {
            for t in 0..4 {
                if j % 4 + PERM[t] == r {
                    buf_f[j] = relation_weights[j / 4 * 4 + t];
                }
            }
        }
        push_batch_f(&mut m, &mut row_idx, &buf_f, g_ext);

        buf_g.fill(G::ZERO);
        for j in 0..1024 {
            for t in 0..4 {
                if j / 4 % 4 + PERM[t] == r {
                    buf_g[j] = a[j % 4].mul(next[j / 16 * 4 + t]);
                }
            }
        }
        push_batch_g(&mut m, &mut row_idx, &buf_g, g_ext);
    }
    assert_eq!(row_idx, ROWS);

    let mut classes = vec![0u8; NCOLS];
    for j in 0..NCOLS {
        classes[j] = if j < 2048 {
            if active[j % 1024] { 3 } else { 2 }
        } else if selected(j - 2048) { 1 } else { 0 };
    }
    let res = eliminate_groups_flat_f5(&mut m, ROWS, NCOLS, &classes, 4);
    [res[0], res[1], res[2], res[3]]
}

/// Direct F-linear check of the 280-column additive mask round map R and terminal map T_mask = D(alpha).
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

fn m31_insert_col(
    basis: &mut Vec<Vec<M31>>,
    used: &mut [bool],
    rank: &mut usize,
    col: &mut [M31],
) {
    let n = col.len();
    for p in 0..n {
        let factor = col[p];
        if factor == M31::ZERO {
            continue;
        }
        if used[p] {
            subtract_m31(col, &basis[p], p, factor);
        } else {
            let inv = factor.try_inv().unwrap();
            normalise_m31(col, p, inv);
            basis[p].copy_from_slice(col);
            used[p] = true;
            *rank += 1;
            break;
        }
    }
}

fn m31_rank_subset(balanced: &[Vec<M31>], n_obs: usize, pred: impl Fn(usize) -> bool) -> usize {
    let mut basis = vec![vec![M31::ZERO; n_obs]; n_obs];
    let mut used = vec![false; n_obs];
    let mut rank = 0usize;
    let mut col = vec![M31::ZERO; n_obs];
    for row in 0..1023 {
        if rank == n_obs {
            break;
        }
        if pred(row) {
            col.copy_from_slice(&balanced[row]);
            m31_insert_col(&mut basis, &mut used, &mut rank, &mut col);
        }
    }
    rank
}

pub fn trace_guard_w24(
    w: &PointWeightsF5W24,
    queries: &[u32],
    ood_count: usize,
) -> Result<([usize; 27], usize), Error> {
    use aspis_core::r0::domain;
    use aspis_core::r0::fold::phi_inverse;
    use aspis_statement::pool_v1::f5w24_copy::ACTIVE_ROW_MASKS_24;
    use aspis_statement::pool_v1::f5w24_trace::is_free_base_cell_24;
    use crate::transport::Variant;

    assert_eq!(queries.len(), QUERIES);
    let n_f_kinds = 4 + ood_count;
    let q_base = 5 * n_f_kinds;
    let n_obs = q_base + 4 * queries.len();
    let mut raw = vec![vec![M31::ZERO; n_obs]; 1024];

    for j in 0..1024 {
        let r = Variant::S2.row(j);
        for kind in 1..=n_f_kinds {
            let val = w.raw(kind, j);
            let off = 5 * (kind - 1);
            for limb in 0..5 {
                raw[r][off + limb] = M31(val.0[limb]);
            }
        }
    }

    let mut qi = 0;
    while qi < queries.len() {
        let u = queries[qi];
        let fibre = match FibreIndex::new(u as usize) { Ok(f) => f, Err(_) => break };
        let pt = domain::fibre_point(fibre);
        let lbasis = basis_m31(line_node(fibre));
        let unit_cols: [[M31; 4]; 4] = core::array::from_fn(|k| {
            let mut e = [M31::ZERO; 4];
            e[k] = M31::ONE;
            phi_inverse(pt.x, pt.y, e)
        });
        let off = q_base + 4 * qi;
        for j in 0..256 {
            let bj = lbasis[j];
            for k in 0..4 {
                let r = Variant::S2.row(4 * j + k);
                for s in 0..4 {
                    raw[r][off + s] = bj.mul(unit_cols[k][s]);
                }
            }
        }
        qi += 1;
    }
    if qi != queries.len() { return Err(Error::Query); }

    let dep = raw[1023].clone();
    let mut balanced = vec![vec![M31::ZERO; n_obs]; 1023];
    for row in 0..1023 {
        let inactive = ACTIVE_ROW_MASKS_24[row >> 4u32] & (1u16 << ((row & 15) as u32)) == 0;
        if inactive {
            for i in 0..n_obs {
                balanced[row][i] = raw[row][i].sub(dep[i]);
            }
        } else {
            balanced[row].copy_from_slice(&raw[row]);
        }
    }

    let mut full = n_obs;
    let mut full_computed = false;
    let mut col_ranks = [0usize; 27];
    let mut col = 0;
    while col < 27 {
        let rank = m31_rank_subset(&balanced, n_obs, |r| is_free_base_cell_24(r, col));
        col_ranks[col] = rank;
        if rank < n_obs {
            if !full_computed {
                full = m31_rank_subset(&balanced, n_obs, |_| true);
                full_computed = true;
            }
            if rank != full {
                break;
            }
        }
        col += 1;
    }
    if col != 27 { return Err(Error::Rejected); }
    Ok((col_ranks, full))
}

pub fn check_proof_guard_f5<H: Digest32>(
    public: &PairForestTerminalStatement24,
    proof: &[u8],
    hash: H,
) -> Result<([usize; 4], [usize; 27]), Error> {
    let mut g = [G::ZERO; COLS];
    let p = PreparedF5W24::from_proof(public, proof, hash, &mut g)?;
    let w = PointWeightsF5W24::new(*p.point_alpha, &p.z)?;
    let r = ranks_joint_g(&w, &w.materialize(p.kappa), [g[27], g[28], g[29]], p.alpha, &p.queries);
    if !hiding_rank_f5(r, g[27], g[28]) {
        return Err(Error::Rejected);
    }
    let (base_ranks, _) = trace_guard_w24(&w, &p.queries, p.z.len())?;
    Ok((r, base_ranks))
}

fn pivot_f5(m: &mut [F], rows: usize, cols: usize, j: usize, rank: usize,
            nonzero_cols: &mut Vec<usize>) -> usize {
    let mut i = rank;
    while i < rows && m[i * cols + j] == F::ZERO { i += 1; }
    if i == rows { return rank; }
    if i != rank {
        let r_off = rank * cols;
        let i_off = i * cols;
        for k in 0..cols {
            m.swap(r_off + k, i_off + k);
        }
    }
    let base = rank * cols;
    let inv = m[base + j].try_inv().unwrap();
    normalise_f5(m, base, cols, inv, nonzero_cols);
    for r in rank+1..rows {
        let off = r * cols;
        let x = m[off + j];
        if x != F::ZERO { subtract_f5(m, base, off, x, nonzero_cols); }
    }
    rank + 1
}

fn normalise_m31(col: &mut [M31], p: usize, inv: M31) {
    for i in p..col.len() { col[i] = col[i].mul(inv); }
}

fn subtract_m31(col: &mut [M31], pivot: &[M31], p: usize, factor: M31) {
    for i in p..col.len() { col[i] = col[i].sub(factor.mul(pivot[i])); }
}

fn normalise_f5(m: &mut [F], base: usize, cols: usize, inv: F, nz: &mut Vec<usize>) {
    nz.clear();
    for k in 0..cols {
        let y = m[base + k];
        if y != F::ZERO {
            m[base + k] = y.mul(inv);
            nz.push(k);
        }
    }
}

fn subtract_f5(m: &mut [F], base: usize, off: usize, x: F, nz: &[usize]) {
    for t in 0..nz.len() {
        let k = nz[t];
        m[off + k] = m[off + k].sub(x.mul(m[base + k]));
    }
}
