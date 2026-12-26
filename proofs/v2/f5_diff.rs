//! Native release differential tests for quintic F = M31[X]/(X^5 - X - 6):
//! - Field arithmetic (add, sub, neg, mul, mul_add, square, pow5, mul_m31, pack_base4)
//! - DenseDot and ScalarDot up to 4,096 maximal-limb terms
//! - Itoh-Tsujii inversion inv_f (10,000 random + edge cases)
//! - Nonzero sampler gamma_sample_f against exact 256-bit mod (P^5 - 1) + 1
//! - OOD circle parameterisation over F \ M31 (x^2 + y^2 == 1, M31 subfield rejection,
//!   counter-redraw advancement across synthetic M31 collisions, 16-attempt exhaustion)
//! - PointWeightsF5::at_table vs direct 1,024-term inner product
//! - Unconditional round-and-terminal F-rank round_ranks_f5 at alpha = 0, M^10, and random F^10

use aspis_core::digest::Digest32;
use aspis_core::field::quintic::{
    circle_point_from_param_f, gamma_sample_f, inv_f, m31_dot, ordinary_sample_f, pack_base4,
    DenseDot, Quintic as F, QuinticCirclePoint, ScalarDot, P_U32,
};
use aspis_core::field::M31;
use aspis_r1_cost_probe::f5_rank::{ranks_joint_f5, ranks_single_f5, round_ranks_f5, hiding_rank_f5};
use aspis_r1_cost_probe::f5_verify::sample_ood_f_one;
use aspis_r1_cost_probe::f5_weights::{powers_f, PointWeightsF5};

const P: i128 = 2_147_483_647;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn m31(&mut self) -> M31 {
        M31((self.next() % (P as u64)) as u32)
    }
    fn f(&mut self) -> F {
        F([
            self.m31().0,
            self.m31().0,
            self.m31().0,
            self.m31().0,
            self.m31().0,
        ])
    }
}

fn rem_p(x: i128) -> u32 {
    let r = x.rem_euclid(P);
    r as u32
}

fn ref_mul(a: F, b: F) -> F {
    let mut c = [0i128; 9];
    for i in 0..5 {
        for j in 0..5 {
            c[i + j] += (a.0[i] as i128) * (b.0[j] as i128);
        }
    }
    // X^5 = X + 6
    F([
        rem_p(c[0] + 6 * c[5]),
        rem_p(c[1] + c[5] + 6 * c[6]),
        rem_p(c[2] + c[6] + 6 * c[7]),
        rem_p(c[3] + c[7] + 6 * c[8]),
        rem_p(c[4] + c[8]),
    ])
}

fn ref_add(a: F, b: F) -> F {
    F(core::array::from_fn(|i| rem_p(a.0[i] as i128 + b.0[i] as i128)))
}

fn ref_sub(a: F, b: F) -> F {
    F(core::array::from_fn(|i| rem_p(a.0[i] as i128 - b.0[i] as i128)))
}

/// Exact reference for `(rank(block) mod (P^5 - 1)) + 1` via 256-bit long division in u128/base-2^32.
fn ref_gamma_sample_f(block: &[u8; 32]) -> F {
    // Compute value mod (P^5 - 1) using base 2^32 limbs (little-endian).
    // P^5 - 1 < 2^155; use u256 arithmetic via [u128; 2] or repeated Horner with 2^32 mod (P^5 - 1).
    let p5: u128 = (P as u128).pow(5);
    let m: u128 = p5 - 1;
    // Note: 2^32 * (m - 1) < 2^187 > 2^128, so multiply by 2^16 twice (2^16 * m < 2^171 -> still > 2^128!).
    // Instead shift 1 bit at a time: 256 steps, always < 2 * m < 2^156 -> still > 2^128!
    // Use base-P digits directly with exact 256-bit long division by P, then reduce lo + hi mod (P^5 - 1).
    let mut limbs: [u32; 8] = core::array::from_fn(|i| {
        u32::from_le_bytes(block[4 * i..4 * i + 4].try_into().unwrap())
    });
    let mut digits = [0u32; 9];
    for d in 0..9 {
        let mut rem = 0u64;
        for j in (0..8).rev() {
            let num = (rem << 32) | (limbs[j] as u64);
            limbs[j] = (num / (P as u64)) as u32;
            rem = num % (P as u64);
        }
        digits[d] = rem as u32;
    }
    assert_eq!(limbs, [0; 8]);
    // Convert lo = sum_{i=0..5} digits[i] * P^i and hi = sum_{i=0..4} digits[5+i] * P^i.
    // Both lo and hi fit easily in u128? Wait: P^5 ≈ 2^155 > 2^128!
    // Represent base-P 5-digit numbers directly:
    // (lo + hi) mod (P^5 - 1), then + 1:
    // Since 0 <= lo < P^5 and 0 <= hi < P^4 < P^5 - 1, lo + hi < 2*(P^5 - 1).
    // Compute s = lo + hi in base P (6 digits):
    let mut s = [0u32; 6];
    let mut carry = 0u64;
    for i in 0..5 {
        let hi_i = if i < 4 { digits[5 + i] as u64 } else { 0 };
        let sum = digits[i] as u64 + hi_i + carry;
        s[i] = (sum % (P as u64)) as u32;
        carry = sum / (P as u64);
    }
    s[5] = carry as u32;
    // Compare s >= P^5 - 1 (all 5 digits == P-1, or s[5] > 0)
    let ge_m = s[5] > 0 || (0..5).all(|i| s[i] == P_U32 - 1);
    if ge_m {
        // Subtract (P^5 - 1) = add 1 and subtract P^5
        let mut c = 1u64;
        for i in 0..5 {
            let sum = s[i] as u64 + c;
            s[i] = (sum % (P as u64)) as u32;
            c = sum / (P as u64);
        }
        s[5] = s[5] + (c as u32) - 1;
        assert_eq!(s[5], 0);
    }
    // Now 0 <= s < P^5 - 1; add 1:
    let mut c = 1u64;
    for i in 0..5 {
        let sum = s[i] as u64 + c;
        s[i] = (sum % (P as u64)) as u32;
        c = sum / (P as u64);
    }
    assert_eq!(c, 0);
    let _ = m;
    F([s[0], s[1], s[2], s[3], s[4]])
}

#[derive(Clone, Copy)]
struct SyntheticOodHash {
    fail_until: u8,
}

impl Digest32 for SyntheticOodHash {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        // Detect counter squeeze: parts == [&absorbed, &[1, counter]]
        if parts.len() == 2 && parts[1].len() == 2 && parts[1][0] == 1 {
            let counter = parts[1][1];
            let mut out = [0u8; 32];
            if counter < self.fail_until {
                // Element in M31 subfield: remainder = 42 + counter < P
                out[0] = 42 + counter;
                return out;
            } else {
                // Element outside M31: set higher limb nonzero (P = 2^31 - 1, so 2^32 = 2*P + 2 -> d1 = 2 != 0)
                out[4] = 1 + counter;
                return out;
            }
        }
        // Standard SHA-256 otherwise
        aspis_prover::HOST_HASH(parts)
    }
}

fn main() {
    assert!(!cfg!(debug_assertions), "run f5_diff in release mode");
    let mut rng = Rng(0x5a17_f500_2026_1213);

    // 1. Field arithmetic (10,000 random + edge cases)
    let max_f = F([P_U32 - 1; 5]);
    let edges = [F::ZERO, F::ONE, F::X, max_f, F([0, 0, 0, 0, P_U32 - 1])];
    for &a in &edges {
        for &b in &edges {
            assert_eq!(a.add(b), ref_add(a, b));
            assert_eq!(a.sub(b), ref_sub(a, b));
            assert_eq!(a.mul(b), ref_mul(a, b));
            assert_eq!(a.mul_add(b, max_f), ref_add(ref_mul(a, b), max_f));
            assert_eq!(a.square(), ref_mul(a, a));
            assert_eq!(a.pow5(), ref_mul(ref_mul(ref_mul(a, a), ref_mul(a, a)), a));
        }
    }
    for _ in 0..10_000 {
        let a = rng.f();
        let b = rng.f();
        let c = rng.f();
        let s = rng.m31();
        assert_eq!(a.add(b), ref_add(a, b));
        assert_eq!(a.sub(b), ref_sub(a, b));
        assert_eq!(a.neg(), ref_sub(F::ZERO, a));
        assert_eq!(a.mul(b), ref_mul(a, b));
        assert_eq!(a.mul_add(b, c), ref_add(ref_mul(a, b), c));
        assert_eq!(a.square(), ref_mul(a, a));
        assert_eq!(a.mul_m31(s), ref_mul(a, F::from_m31(s)));
        let x2 = F::X.square();
        let x3 = x2.mul(F::X);
        let d = rng.f();
        let packed = pack_base4(&[a, b, c, d]);
        let expected = ref_add(
            ref_add(a, ref_mul(b, F::X)),
            ref_add(ref_mul(c, x2), ref_mul(d, x3)),
        );
        assert_eq!(packed, expected);
    }

    // 2. DenseDot & ScalarDot up to 4,096 maximal-limb terms
    let mut dd = DenseDot::new();
    let mut sd = ScalarDot::new();
    let mut ref_d = F::ZERO;
    let mut ref_s = F::ZERO;
    for _ in 0..4096 {
        dd.push(max_f, max_f);
        sd.push(max_f, M31(P_U32 - 1));
        ref_d = ref_add(ref_d, ref_mul(max_f, max_f));
        ref_s = ref_add(ref_s, ref_mul(max_f, F::from_m31(M31(P_U32 - 1))));
    }
    assert_eq!(dd.finish(), ref_d);
    assert_eq!(sd.finish(), ref_s);
    let xs: Vec<F> = (0..128).map(|_| rng.f()).collect();
    let ws: Vec<M31> = (0..128).map(|_| rng.m31()).collect();
    let mut ref_m = F::ZERO;
    for i in 0..128 {
        ref_m = ref_add(ref_m, ref_mul(xs[i], F::from_m31(ws[i])));
    }
    assert_eq!(m31_dot(&xs, &ws), ref_m);

    // 3. Itoh-Tsujii inversion inv_f (10,000 cases + zero + edges)
    assert_eq!(inv_f(F::ZERO), None);
    for &e in &edges[1..] {
        let iv = inv_f(e).unwrap();
        assert_eq!(e.mul(iv), F::ONE);
    }
    for _ in 0..10_000 {
        let a = rng.f();
        if a == F::ZERO {
            assert_eq!(inv_f(a), None);
        } else {
            let iv = inv_f(a).unwrap();
            assert_eq!(a.mul(iv), F::ONE);
        }
    }

    // 4. gamma_sample_f vs exact reference (10,000 random + exact boundaries)
    let mut boundary_blocks = vec![[0u8; 32], [0xffu8; 32]];
    // Construct block with exact value P^5 - 2, P^5 - 1, P^5
    for delta in [-2i128, -1, 0, 1] {
        // Compute (P^5 + delta) in bytes (32 bytes LE)
        // P = 2^31 - 1 -> P^5 = (2^31 - 1)^5 = 2^155 - 5*2^124 + 10*2^93 - 10*2^62 + 5*2^31 - 1
        // Compute in base 2^32 cleanly using u64 arithmetic:
        let mut val = [0u64; 8];
        val[0] = 1;
        for _ in 0..5 {
            let mut carry = 0u64;
            for l in &mut val {
                let prod = (*l) * (P as u64) + carry;
                *l = prod & 0xffff_ffff;
                carry = prod >> 32;
            }
        }
        if delta < 0 {
            let mut borrow = (-delta) as u64;
            for l in &mut val {
                if *l >= borrow {
                    *l -= borrow;
                    borrow = 0;
                    break;
                } else {
                    *l = (*l + (1u64 << 32)) - borrow;
                    borrow = 1;
                }
            }
        } else if delta > 0 {
            let mut carry = delta as u64;
            for l in &mut val {
                let s = *l + carry;
                *l = s & 0xffff_ffff;
                carry = s >> 32;
            }
        }
        let mut blk = [0u8; 32];
        for i in 0..8 {
            blk[4 * i..4 * i + 4].copy_from_slice(&(val[i] as u32).to_le_bytes());
        }
        boundary_blocks.push(blk);
    }
    for blk in &boundary_blocks {
        let got = gamma_sample_f(blk);
        let expected = ref_gamma_sample_f(blk);
        assert_ne!(got, F::ZERO);
        assert_eq!(got, expected);
    }
    for _ in 0..10_000 {
        let mut blk = [0u8; 32];
        for chunk in blk.chunks_exact_mut(8) {
            chunk.copy_from_slice(&rng.next().to_le_bytes());
        }
        let got = gamma_sample_f(&blk);
        assert_ne!(got, F::ZERO);
        assert_eq!(got, ref_gamma_sample_f(&blk));
        let ord = ordinary_sample_f(&blk);
        assert!(ord.0.iter().all(|&l| l < P_U32));
    }

    // 5. OOD circle parameterisation & synthetic counter redraw / exhaustion
    for m in [0u32, 1, 2, 42, P_U32 - 1] {
        assert_eq!(circle_point_from_param_f(F::from_m31(M31(m))), None);
    }
    for _ in 0..1_000 {
        let t = rng.f();
        if (t.0[1] | t.0[2] | t.0[3] | t.0[4]) == 0 {
            assert_eq!(circle_point_from_param_f(t), None);
        } else {
            let pt = circle_point_from_param_f(t).unwrap();
            assert_eq!(pt.x.square().add(pt.y.square()), F::ONE);
        }
    }
    let state0 = [0x11u8; 32];
    for fails in 0..16u8 {
        let h = SyntheticOodHash { fail_until: fails };
        let (pt, next) = sample_ood_f_one(state0, 25, b"record", h).expect("must succeed");
        assert_eq!(pt.x.square().add(pt.y.square()), F::ONE);
        // Verify next state absorbed the exact accepting counter
        let absorbed = aspis_prover::HOST_HASH(&[&state0, &[0, 0xa0 + 25], b"record"]);
        assert_eq!(next, aspis_prover::HOST_HASH(&[&absorbed, &[2, fails]]));
    }
    assert_eq!(
        sample_ood_f_one(state0, 25, b"record", SyntheticOodHash { fail_until: 16 }),
        None
    );

    // 6. PointWeightsF5::at_table vs direct 1,024-term inner product
    for _ in 0..10 {
        let alpha: [F; 10] = core::array::from_fn(|_| rng.f());
        let z0 = circle_point_from_param_f(F([rng.m31().0, 1, rng.m31().0, rng.m31().0, rng.m31().0])).unwrap();
        let z1 = circle_point_from_param_f(F([rng.m31().0, 2, rng.m31().0, rng.m31().0, rng.m31().0])).unwrap();
        let w = PointWeightsF5::new(alpha, &[z0, z1]).unwrap();
        let fold = [rng.f(), rng.f()];
        let kappa = rng.f();
        let r: [F; 6] = core::array::from_fn(|_| rng.f());
        let digits: [[F; 4]; 3] = core::array::from_fn(|d| {
            let (a, b) = (r[2 * d], r[2 * d + 1]);
            let ab = a.mul(b);
            [F::ONE.sub(a).sub(b).add(ab), a.sub(ab), b.sub(ab), ab]
        });
        let mut eq = [F::ZERO; 64];
        for j in 0..64 {
            eq[j] = digits[0][j & 3]
                .mul(digits[1][(j >> 2) & 3])
                .mul(digits[2][j >> 4]);
        }
        let fast = w.at_table(fold, kappa, r, &eq, &digits);
        let kp = powers_f::<7>(kappa);
        let mut direct = F::ZERO;
        for j in 0..64 {
            let mut row_w = F::ZERO;
            for k in 0..7 {
                row_w = row_w.add(kp[k].mul(w.dual_raw(k, j, &fold)));
            }
            direct = direct.add(eq[j].mul(row_w));
        }
        assert_eq!(fast, direct);
    }

    // 7. Unconditional round_ranks_f5 (alpha = 0, M^10, random F^10) + random opening-map ranks
    assert_eq!(round_ranks_f5(&[F::ZERO; 10]), [271, 1, 271]);
    let alpha_m: [F; 10] = core::array::from_fn(|_| F::from_m31(rng.m31()));
    assert_eq!(round_ranks_f5(&alpha_m), [271, 1, 271]);
    let alpha_f: [F; 10] = core::array::from_fn(|_| rng.f());
    assert_eq!(round_ranks_f5(&alpha_f), [271, 1, 271]);

    // 8 random challenge sets for ranks_joint_f5 & ranks_single_f5
    for case in 0..8 {
        let alpha: [F; 10] = core::array::from_fn(|_| rng.f());
        let z0: QuinticCirclePoint =
            circle_point_from_param_f(F([rng.m31().0, 1 + case, rng.m31().0, rng.m31().0, rng.m31().0]))
                .unwrap();
        let z1: QuinticCirclePoint =
            circle_point_from_param_f(F([rng.m31().0, 20 + case, rng.m31().0, rng.m31().0, rng.m31().0]))
                .unwrap();
        let w = PointWeightsF5::new(alpha, &[z0, z1]).unwrap();
        let kappa = rng.f();
        let gamma = rng.f();
        let fold = [rng.f(), rng.f()];
        let mut queries = Vec::with_capacity(17);
        while queries.len() < 17 {
            let q = (rng.next() & ((1 << 24) - 1)) as u32;
            if !queries.contains(&q) {
                queries.push(q);
            }
        }
        let weights = w.materialize(kappa);
        let rj = ranks_joint_f5(&w, &weights, gamma, fold, &queries);
        let (rd, rh) = ranks_single_f5(&w, &weights, fold, &queries);
        assert!(hiding_rank_f5(rj), "random case {case} joint {rj:?}");
        assert_eq!(rd[1], rd[0] + 1, "random case {case} D {rd:?}");
        assert_eq!(rh[1], rh[0], "random case {case} H {rh:?}");
        println!(
            "rank_random,{case},{},{},{},{},{},{},{},true",
            rj[0], rj[1], rj[2], rd[0], rd[1], rh[0], rh[1]
        );
    }

    println!("f5_diff: ALL 7 DIFFERENTIAL AND RANK GROUPS PASSED");
}
