// K-linear observations of one mask column for fixed challenges.
use aspis_core::{
    field::{WideExact as E, M31, QM31 as K},
    r0::domain::FibreIndex,
};
use aspis_r1_cost_probe::{
    compact as c,
    fast_domain::line_node,
    prover::fold,
    transport::Variant,
    verifier::{Prepared, View},
    weights::{powers, Weights, PERM},
};

fn add_pair(matrix: &mut Vec<Vec<K>>, row: Vec<E>) {
    matrix.push(row.iter().map(|x| x.c0()).collect());
    matrix.push(row.iter().map(|x| x.c1()).collect());
}

fn basis(mut x: M31) -> Vec<M31> {
    let mut a = vec![M31::ONE];
    for _ in 0..8 {
        for j in 0..a.len() {
            a.push(a[j].mul(x));
        }
        x = x.mul(x).double().sub(M31::ONE);
    }
    a
}

fn check_rank(p: &Prepared, split: bool) {
    assert!(!cfg!(debug_assertions));
    let w = Weights::new(Variant::S2, &p.semantic_alpha, &p.z).unwrap();
    let a = powers::<4>(p.alpha[0]);
    let b = powers::<4>(p.alpha[1]);
    let mut m: Vec<Vec<K>> = vec![];
    for k in 0..7 {
        m.push((0..1024).map(|j| w.raw(k, j)).collect());
    }

    // Fix each coefficient of the twice-folded message separately.
    for j in 0..64 {
        let mut row = vec![E::ZERO; 1024];
        for s in 0..16 {
            row[16 * j + s] = a[s % 4].mul(b[s / 4]);
        }
        add_pair(&mut m, row);
    }
    for u in p.queries {
        let base = basis(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            let mut row = vec![K::ZERO; 1024];
            for j in 0..256 {
                row[4 * j + s] = K::ONE.mul_m31(base[j]);
            }
            m.push(row);
            // The next four line values share the basis from digit two up.
            let mut row = vec![E::ZERO; 1024];
            for j in 0..64 {
                for t in 0..4 {
                    row[16 * j + 4 * s + t] = a[t].mul_m31(base[4 * j]);
                }
            }
            add_pair(&mut m, row);
        }
    }
    // Include both seven-coefficient opening polynomials.
    let weights = w.materialize(p.kappa).unwrap();
    let next = fold(&weights, p.alpha[0], true);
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
        add_pair(&mut m, first);
        add_pair(&mut m, second);
    }
    let used = |j: usize| j < 320 && if split { j % 16 >= 2 } else { j % 32 < 28 };
    let mut rank = 0;
    let mut spare = 0;
    for live in [false, true] {
        for j in (0..1024).filter(|&j| used(j) == live) {
            let Some(i) = (rank..m.len()).find(|&i| m[i][j] != K::ZERO) else {
                continue;
            };
            m.swap(rank, i);
            let (top, bottom) = m.split_at_mut(rank + 1);
            let pivot = &mut top[rank];
            let inv = pivot[j].try_inv().unwrap();
            for x in pivot.iter_mut() {
                *x = x.mul(inv);
            }
            for row in bottom {
                let v = row[j];
                if v == K::ZERO {
                    continue;
                }
                for (x, &y) in row.iter_mut().zip(pivot.iter()) {
                    *x = x.sub(v.mul(y));
                }
            }
            rank += 1;
        }
        if !live {
            spare = rank;
        }
    }
    println!(
        "{} rows, spare rank {spare}, rank {rank}, mask dimensions {}",
        m.len(),
        280 + spare - rank
    );
    assert_eq!(
        rank - spare,
        1,
        "more constraints than the public evaluation"
    );
}
