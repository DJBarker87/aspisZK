// Fixed-challenge K-linear rank probe for the repaired 562-entry mask and E-valued OOD points.
use std::{vec, vec::Vec};
use aspis_core::{
    field::{WideExact as E, QM31 as K, M31},
    r0::domain::FibreIndex,
};
use aspis_r1_cost_probe::{
    fast_domain::line_node,
    prover::fold,
    weights::{powers, PointWeights, PERM},
};

fn pair(m: &mut Vec<Vec<K>>, row: Vec<E>) {
    m.push(row.iter().map(|x| x.c0()).collect());
    m.push(row.iter().map(|x| x.c1()).collect());
}
fn individual(m: &mut Vec<Vec<K>>, row: Vec<E>) {
    for d in [false, true] {
        let mut v = vec![E::ZERO; 2048];
        v[if d { 1024..2048 } else { 0..1024 }].copy_from_slice(&row);
        pair(m, v);
    }
}
fn batched(m: &mut Vec<Vec<K>>, row: Vec<E>, gamma: E) {
    let mut v = row.clone();
    v.extend(row.iter().map(|x| x.mul(gamma)));
    pair(m, v);
}
fn basis(mut x: M31) -> Vec<M31> {
    let mut v = vec![M31::ONE];
    for _ in 0..8 {
        for j in 0..v.len() {
            v.push(v[j].mul(x));
        }
        x = x.mul(x).double().sub(M31::ONE);
    }
    v
}

pub const EXTRA_MASK_INDEX: usize = 448;

pub fn selected(j: usize) -> bool {
    j == EXTRA_MASK_INDEX || (((64..320).contains(&j) || j >= 960) && j % 16 < 14)
}

// Return successive ranks on spare cells S, selected mask cells H (562 entries), and active G (214 entries).
pub fn ranks(w: &PointWeights, weights: &[E], gamma: E, alpha: [E; 2], queries: &[u32]) -> [usize; 3] {
    assert!(!cfg!(debug_assertions));
    assert_eq!(queries.len(), 17);
    let a = powers::<4>(alpha[0]);
    let b = powers::<4>(alpha[1]);
    let mut m = Vec::new();
    for k in 0..7 {
        individual(&mut m, (0..1024).map(|j| w.raw(k, j)).collect());
    }
    for block in 0..64 {
        let mut row = vec![E::ZERO; 1024];
        for s in 0..16 {
            row[16 * block + s] = a[s % 4].mul(b[s / 4]);
        }
        batched(&mut m, row, gamma);
    }
    for &u in queries {
        let base = basis(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            let mut row = vec![E::ZERO; 1024];
            for j in 0..256 {
                row[4 * j + s] = E::ONE.mul_m31(base[j]);
            }
            individual(&mut m, row);
            let mut row = vec![E::ZERO; 1024];
            for j in 0..64 {
                for t in 0..4 {
                    row[16 * j + 4 * s + t] = a[t].mul_m31(base[4 * j]);
                }
            }
            batched(&mut m, row, gamma);
        }
    }
    let next = fold(weights, alpha[0], true);
    for r in 0..7 {
        let mut first = vec![E::ZERO; 1024];
        let mut second = first.clone();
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
        batched(&mut m, first, gamma);
        batched(&mut m, second, gamma);
    }
    let active = |j: usize| w.raw(0, j) == E::ZERO;
    assert_eq!((0..1024).filter(|&j| active(j)).count(), 214);
    assert_eq!((0..1024).filter(|&j| selected(j)).count(), 281);
    assert!((0..1024).all(|j| !selected(j) || !active(j)));
    let mut rank = 0;
    let mut out = [0; 3];
    for group in 0..3 {
        for j in 0..2048 {
            let class = if j < 1024 && active(j) {
                2
            } else if selected(j % 1024) {
                1
            } else {
                0
            };
            if class != group {
                continue;
            }
            let Some(i) = (rank..m.len()).find(|&i| m[i][j] != K::ZERO) else {
                continue;
            };
            m.swap(i, rank);
            let (top, rest) = m.split_at_mut(rank + 1);
            let p = &mut top[rank];
            let inv = p[j].try_inv().unwrap();
            for x in p.iter_mut() {
                *x = x.mul(inv);
            }
            for row in rest {
                let x = row[j];
                if x == K::ZERO {
                    continue;
                }
                for k in 0..2048 {
                    row[k] = row[k].sub(x.mul(p[k]));
                }
            }
            rank += 1;
        }
        out[group] = rank;
    }
    out
}

// With 562 selected K coefficients (including d[448], g[448] at weight v):
// T_sep = (D(alpha), G(alpha)) unconditionally has rank 4 and is zero on S and C.
// r[1] == r[0] + 4 holds iff ker(O) projected onto H equals ker(T_sep) (dim 558),
// giving 558 - 18 = 540 conditioned round-mask dimensions; r[2] == r[1] ensures
// full compensation of active G copy-helper changes.
pub fn hiding_rank(r: [usize; 3]) -> bool {
    r[1] == r[0] + 4 && r[2] == r[1]
}

pub fn check_compact<H: aspis_core::Digest32>(
    public: aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public<'_>,
    bytes: &[u8],
    hash: H,
) -> Result<(), aspis_r1_cost_probe::verifier::Error> {
    use aspis_r1_cost_probe::{
        compact as c,
        transport::Variant,
        verifier::{Error, Prepared, View},
    };
    if bytes.len() != c::MAX_PROOF {
        return Err(Error::Parse);
    }
    let mut semantic = vec![0; c::LOGICAL_SEMANTIC];
    let mut y1 = vec![0; c::LOGICAL_Y1];
    c::expand_semantic(&bytes[c::OFF_SEMANTIC..c::OFF_Y1], &mut semantic)?;
    y1.copy_from_slice(&bytes[c::OFF_Y1..c::OFF_INACTIVE]);
    let v = View {
        variant: Variant::S2,
        semantic: &semantic,
        y1: &y1,
        inactive: E::from_le_bytes(&bytes[c::OFF_INACTIVE..c::OFF_INACTIVE + 32])
            .ok_or(Error::Parse)?,
        round0: &bytes[c::OFF_ROUND0..c::OFF_FOLDED_ROOT],
        folded_root: Some(
            bytes[c::OFF_FOLDED_ROOT..c::OFF_FOLDED_ROOT + 32]
                .try_into()
                .map_err(|_| Error::Parse)?,
        ),
        round1: &bytes[c::OFF_ROUND1..c::OFF_FINAL],
        final_message: &bytes[c::OFF_FINAL..c::OFF_OPENINGS],
        query_bytes: &[],
    };
    let mut g = [E::ZERO; 29];
    let p = Prepared::from_point(public, &v, hash, &mut g)?;
    let w = PointWeights::new(
        **p.point_alpha.as_ref().ok_or(Error::Parse)?,
        p.wide_z.as_ref().ok_or(Error::Parse)?,
    )?;
    if hiding_rank(ranks(&w, &w.materialize(p.kappa), p.gamma, p.alpha, &p.queries)) {
        Ok(())
    } else {
        Err(Error::Rejected)
    }
}

fn dense_rank(mut m: Vec<Vec<K>>) -> usize {
    let mut rank = 0;
    let cols = m[0].len();
    for j in 0..cols {
        let Some(i) = (rank..m.len()).find(|&i| m[i][j] != K::ZERO) else {
            continue;
        };
        m.swap(i, rank);
        let (top, rest) = m.split_at_mut(rank + 1);
        let p = &mut top[rank];
        let iv = p[j].try_inv().unwrap();
        for x in &mut p[j..] {
            *x = x.mul(iv);
        }
        for row in rest {
            let x = row[j];
            if x == K::ZERO {
                continue;
            }
            for k in j..cols {
                row[k] = row[k].sub(x.mul(p[k]));
            }
        }
        rank += 1;
    }
    rank
}

// Direct check of the repaired 562-column additive mask round map R and separate
// terminal constraints T_sep = (G(alpha), D(alpha)).
// Columns 0..280: g_{i,j}; 280: g[448]; 281..561: d_{i,j}; 561: d[448].
pub fn round_ranks(alpha: &[E; 10]) -> [usize; 3] {
    let mut rounds = Vec::new();
    let coefficient = |i: usize, j: usize, r: usize, k: usize| {
        if i < r {
            if k == 0 {
                alpha[i].pow(j as u64).mul_m31(M31(1 << (9 - r)))
            } else {
                E::ZERO
            }
        } else if i == r {
            if j == k {
                E::ONE.mul_m31(M31(1 << (9 - r)))
            } else {
                E::ZERO
            }
        } else if k == 0 {
            E::ONE.mul_m31(M31((if j == 0 { 2 } else { 1 }) * (1 << (8 - r))))
        } else {
            E::ZERO
        }
    };
    pair(
        &mut rounds,
        (0..562)
            .map(|j| {
                if j == 280 {
                    E::V.mul(E::V).mul_m31(M31(1024))
                } else if j == 561 {
                    E::V.mul_m31(M31(1024))
                } else if j < 280 {
                    E::V.mul_m31(M31(512 * if j % 28 == 0 { 2 } else { 1 }))
                } else {
                    let jj = j - 281;
                    E::ONE.mul_m31(M31(512 * if jj % 28 == 0 { 2 } else { 1 }))
                }
            })
            .collect(),
    );
    for r in 0..10 {
        for k in 0..28 {
            pair(
                &mut rounds,
                (0..562)
                    .map(|j| {
                        if j == 280 {
                            if k == 0 {
                                E::V.mul(E::V).mul_m31(M31(1 << (9 - r)))
                            } else {
                                E::ZERO
                            }
                        } else if j == 561 {
                            if k == 0 {
                                E::V.mul_m31(M31(1 << (9 - r)))
                            } else {
                                E::ZERO
                            }
                        } else if j < 280 {
                            coefficient(j / 28, j % 28, r, k).mul(E::V)
                        } else {
                            let jj = j - 281;
                            coefficient(jj / 28, jj % 28, r, k)
                        }
                    })
                    .collect(),
            );
        }
    }
    let mut terminal = Vec::new();
    // Lane 0: G(alpha)
    pair(
        &mut terminal,
        (0..562)
            .map(|j| {
                if j < 280 {
                    alpha[j / 28].pow((j % 28) as u64)
                } else if j == 280 {
                    E::V
                } else {
                    E::ZERO
                }
            })
            .collect(),
    );
    // Lane 1: D(alpha)
    pair(
        &mut terminal,
        (0..562)
            .map(|j| {
                if j >= 281 && j < 561 {
                    let jj = j - 281;
                    alpha[jj / 28].pow((jj % 28) as u64)
                } else if j == 561 {
                    E::V
                } else {
                    E::ZERO
                }
            })
            .collect(),
    );
    let r = dense_rank(rounds.clone());
    let f = dense_rank(terminal.clone());
    rounds.extend(terminal);
    [r, f, dense_rank(rounds)]
}
