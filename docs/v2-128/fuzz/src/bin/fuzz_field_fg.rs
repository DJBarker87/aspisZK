//! Differential fuzzer for quintic F = M31[X]/(X^5 - X - 6) and decic
//! G = F[Y]/(Y^2 + 1) arithmetic against an independent schoolbook i128 reference.
//!
//! Coverage buckets track canonical accept/reject paths, zero/boundary operands,
//! inversion zero vs nonzero, circle-point singular vs regular parameters, and
//! every arithmetic kernel exercised.

use aspis_core::field::decic::{gamma_sample_g, ordinary_sample_g, Decic as G, DenseDotGF};
use aspis_core::field::quintic::{
    circle_point_from_param_f, double_x_f, gamma_sample_f, inv_f, m31_dot, m31_inv,
    ordinary_sample_f, pack_base4, sum_products2, sum_products3, sum_products3_prepared,
    sum_products4, DenseDot, Prepared, Quintic as F, ScalarDot, P_U32,
};
use aspis_core::field::{M31, P};
use aspis_v2_fuzz::rng::{load_corpus, save_crash, Coverage, FuzzConfig, Rng};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::Instant;

const PI: i128 = P as i128;

#[inline(always)]
fn ref_mod(x: i128) -> u32 {
    let r = x.rem_euclid(PI);
    r as u32
}

#[inline(always)]
fn ref_f_add(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    core::array::from_fn(|i| ref_mod(a[i] as i128 + b[i] as i128))
}

#[inline(always)]
fn ref_f_sub(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    core::array::from_fn(|i| ref_mod(a[i] as i128 - b[i] as i128))
}

#[inline(always)]
fn ref_f_neg(a: [u32; 5]) -> [u32; 5] {
    core::array::from_fn(|i| ref_mod(-(a[i] as i128)))
}

/// Independent schoolbook polynomial product mod (X^5 - X - 6, P).
#[inline(always)]
fn ref_f_mul(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    let mut t = [0i128; 9];
    for i in 0..5 {
        for j in 0..5 {
            t[i + j] += (a[i] as i128) * (b[j] as i128);
        }
    }
    // Reduce from degree 8 down to 4 using X^5 = X + 6.
    for d in (5..9).rev() {
        let c = t[d];
        t[d - 5] += 6 * c;
        t[d - 4] += c;
    }
    core::array::from_fn(|i| ref_mod(t[i]))
}

#[inline(always)]
fn ref_f_mul_m31(a: [u32; 5], s: u32) -> [u32; 5] {
    core::array::from_fn(|i| ref_mod((a[i] as i128) * (s as i128)))
}

#[inline(always)]
fn ref_g_add(a: [[u32; 5]; 2], b: [[u32; 5]; 2]) -> [[u32; 5]; 2] {
    [ref_f_add(a[0], b[0]), ref_f_add(a[1], b[1])]
}

#[inline(always)]
fn ref_g_sub(a: [[u32; 5]; 2], b: [[u32; 5]; 2]) -> [[u32; 5]; 2] {
    [ref_f_sub(a[0], b[0]), ref_f_sub(a[1], b[1])]
}

#[inline(always)]
fn ref_g_neg(a: [[u32; 5]; 2]) -> [[u32; 5]; 2] {
    [ref_f_neg(a[0]), ref_f_neg(a[1])]
}

/// Independent schoolbook product in G = F[Y]/(Y^2 + 1).
#[inline(always)]
fn ref_g_mul(a: [[u32; 5]; 2], b: [[u32; 5]; 2]) -> [[u32; 5]; 2] {
    let ac = ref_f_mul(a[0], b[0]);
    let bd = ref_f_mul(a[1], b[1]);
    let ad = ref_f_mul(a[0], b[1]);
    let bc = ref_f_mul(a[1], b[0]);
    [ref_f_sub(ac, bd), ref_f_add(ad, bc)]
}

#[inline(always)]
fn ref_g_mul_f(a: [[u32; 5]; 2], s: [u32; 5]) -> [[u32; 5]; 2] {
    [ref_f_mul(a[0], s), ref_f_mul(a[1], s)]
}

#[inline(always)]
fn ref_f_pow(mut base: [u32; 5], mut exp: u64) -> [u32; 5] {
    let mut acc = [1, 0, 0, 0, 0];
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = ref_f_mul(acc, base);
        }
        exp >>= 1;
        if exp > 0 {
            base = ref_f_mul(base, base);
        }
    }
    acc
}

fn check_canonical(x: F) {
    for &l in &x.0 {
        assert!(l < P, "non-canonical limb {l:#x} produced by F arithmetic");
    }
}

fn check_canonical_g(x: G) {
    check_canonical(x.lo);
    check_canonical(x.hi);
}

fn sample_raw_f(rng: &mut Rng, seeds: &[[u32; 5]], cov: &mut Coverage) -> [u32; 5] {
    match rng.usize(16) {
        0 => {
            cov.mark(0);
            [0; 5]
        }
        1 => {
            cov.mark(1);
            [1, 0, 0, 0, 0]
        }
        2 => {
            cov.mark(2);
            [P - 1; 5]
        }
        3 => {
            cov.mark(3);
            [P - 1, 0, 0, 0, 0]
        }
        4 => {
            cov.mark(4);
            [0, 1, 0, 0, 0] // X
        }
        5 => {
            cov.mark(5);
            [0, 0, 0, 0, 1] // X^4
        }
        6 if !seeds.is_empty() => {
            cov.mark(6);
            seeds[rng.usize(seeds.len())]
        }
        _ => {
            cov.mark(7);
            core::array::from_fn(|_| rng.canonical_m31())
        }
    }
}

fn main() {
    let cfg = FuzzConfig::from_args(10_000_000, 1800, 0xF5F5_2424_0001_0001);
    assert_eq!(P, P_U32);
    let mut rng = Rng::from_seed(cfg.seed);
    let mut cov = Coverage::new(31);

    // Extract canonical 5-limb F elements from any seeded wire fixtures.
    let corpus = load_corpus(cfg.corpus_dir.as_deref());
    let mut seed_fs: Vec<[u32; 5]> = vec![
        [0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0],
        [P - 1, P - 1, P - 1, P - 1, P - 1],
        [P - 1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0],
        [0, 0, 0, 0, 1],
        [1 << 30, (1 << 30) - 1, 1 << 29, (1 << 29) - 1, P - 2],
        [6, 1, 0, 0, 0], // X + 6 = X^5
    ];
    for (_name, bytes) in &corpus {
        if bytes.len() >= 10_000 {
            for off in (8040..9840).step_by(20) {
                if let Some(el) = F::from_le_bytes(&bytes[off..off + 20]) {
                    if seed_fs.len() < 512 {
                        seed_fs.push(el.0);
                    }
                }
            }
        } else if bytes.len() == 20 {
            if let Some(el) = F::from_le_bytes(bytes) {
                seed_fs.push(el.0);
            }
        }
    }

    let start = Instant::now();
    let mut execs: u64 = 0;
    let mut crashes: u64 = 0;
    let mut inv_f_zero: u64 = 0;
    let mut inv_f_ok: u64 = 0;
    let mut inv_g_zero: u64 = 0;
    let mut inv_g_ok: u64 = 0;
    let mut circle_ok: u64 = 0;
    let mut circle_singular: u64 = 0;

    while execs < cfg.execs && start.elapsed().as_secs() < cfg.max_secs {
        // Every iteration checks a full batch of F and G identities against the i128 reference.
        let a_raw = sample_raw_f(&mut rng, &seed_fs, &mut cov);
        let b_raw = sample_raw_f(&mut rng, &seed_fs, &mut cov);
        let c_raw = sample_raw_f(&mut rng, &seed_fs, &mut cov);
        let d_raw = sample_raw_f(&mut rng, &seed_fs, &mut cov);
        let s_raw = rng.canonical_m31();

        let res = catch_unwind(AssertUnwindSafe(|| {
            let a = F(a_raw);
            let b = F(b_raw);
            let c = F(c_raw);
            let d = F(d_raw);
            let s = M31(s_raw);

            // 1. F basic ops vs reference
            let f_add = a.add(b);
            check_canonical(f_add);
            assert_eq!(f_add.0, ref_f_add(a_raw, b_raw), "F::add mismatch");

            let f_sub = a.sub(b);
            check_canonical(f_sub);
            assert_eq!(f_sub.0, ref_f_sub(a_raw, b_raw), "F::sub mismatch");

            let f_neg = a.neg();
            check_canonical(f_neg);
            assert_eq!(f_neg.0, ref_f_neg(a_raw), "F::neg mismatch");

            let f_dbl = a.double();
            check_canonical(f_dbl);
            assert_eq!(f_dbl.0, ref_f_add(a_raw, a_raw), "F::double mismatch");

            let f_ms = a.mul_m31(s);
            check_canonical(f_ms);
            assert_eq!(f_ms.0, ref_f_mul_m31(a_raw, s_raw), "F::mul_m31 mismatch");

            let f_am = a.add_m31(s_raw);
            check_canonical(f_am);
            assert_eq!(f_am.0, ref_f_add(a_raw, [s_raw, 0, 0, 0, 0]), "F::add_m31 mismatch");

            let f_mul = a.mul(b);
            check_canonical(f_mul);
            let ref_ab = ref_f_mul(a_raw, b_raw);
            assert_eq!(f_mul.0, ref_ab, "F::mul mismatch");

            // Commutativity
            assert_eq!(b.mul(a).0, ref_ab, "F::mul commutativity");

            let f_ma = a.mul_add(b, c);
            check_canonical(f_ma);
            assert_eq!(f_ma.0, ref_f_add(ref_ab, c_raw), "F::mul_add mismatch");

            let f_sq = a.square();
            check_canonical(f_sq);
            assert_eq!(f_sq.0, ref_f_mul(a_raw, a_raw), "F::square mismatch");

            let pa = Prepared::new(a);
            assert_eq!(pa.mul(b).0, ref_ab, "Prepared::mul mismatch");
            assert_eq!(pa.mul_add(b, c).0, ref_f_add(ref_ab, c_raw), "Prepared::mul_add mismatch");

            // 2. G basic ops vs reference
            let ga = if (execs & 0x3ff) == 0 {
                G::ZERO
            } else {
                G::new(a, b)
            };
            let gb = G::new(c, d);
            let ga_raw = [ga.lo.0, ga.hi.0];
            let gb_raw = [c_raw, d_raw];

            let g_add = ga.add(gb);
            check_canonical_g(g_add);
            assert_eq!([g_add.lo.0, g_add.hi.0], ref_g_add(ga_raw, gb_raw), "G::add mismatch");

            let g_sub = ga.sub(gb);
            check_canonical_g(g_sub);
            assert_eq!([g_sub.lo.0, g_sub.hi.0], ref_g_sub(ga_raw, gb_raw), "G::sub mismatch");

            let g_neg = ga.neg();
            check_canonical_g(g_neg);
            assert_eq!([g_neg.lo.0, g_neg.hi.0], ref_g_neg(ga_raw), "G::neg mismatch");

            let g_dbl = ga.double();
            check_canonical_g(g_dbl);
            assert_eq!([g_dbl.lo.0, g_dbl.hi.0], ref_g_add(ga_raw, ga_raw), "G::double mismatch");

            let g_af = ga.add_f(c);
            check_canonical_g(g_af);
            assert_eq!([g_af.lo.0, g_af.hi.0], [ref_f_add(ga_raw[0], c_raw), ga_raw[1]], "G::add_f mismatch");

            let g_sf = ga.sub_f(c);
            check_canonical_g(g_sf);
            assert_eq!([g_sf.lo.0, g_sf.hi.0], [ref_f_sub(ga_raw[0], c_raw), ga_raw[1]], "G::sub_f mismatch");

            let g_ms = ga.mul_m31(s);
            check_canonical_g(g_ms);
            assert_eq!(
                [g_ms.lo.0, g_ms.hi.0],
                [ref_f_mul_m31(ga_raw[0], s_raw), ref_f_mul_m31(ga_raw[1], s_raw)],
                "G::mul_m31 mismatch"
            );

            let g_mf = ga.mul_f(c);
            check_canonical_g(g_mf);
            assert_eq!([g_mf.lo.0, g_mf.hi.0], ref_g_mul_f(ga_raw, c_raw), "G::mul_f mismatch");

            let g_mfa = ga.mul_f_add(c, gb);
            check_canonical_g(g_mfa);
            assert_eq!(
                [g_mfa.lo.0, g_mfa.hi.0],
                ref_g_add(ref_g_mul_f(ga_raw, c_raw), gb_raw),
                "G::mul_f_add mismatch"
            );

            let g_mul = ga.mul(gb);
            check_canonical_g(g_mul);
            let ref_gab = ref_g_mul(ga_raw, gb_raw);
            assert_eq!([g_mul.lo.0, g_mul.hi.0], ref_gab, "G::mul mismatch");

            let g_ma = ga.mul_add(gb, G::new(c, a));
            check_canonical_g(g_ma);
            assert_eq!(
                [g_ma.lo.0, g_ma.hi.0],
                ref_g_add(ref_gab, [c_raw, a_raw]),
                "G::mul_add mismatch"
            );

            let g_sq = ga.square();
            check_canonical_g(g_sq);
            assert_eq!([g_sq.lo.0, g_sq.hi.0], ref_g_mul(ga_raw, ga_raw), "G::square mismatch");

            // Difference of squares identity in G
            let diff_sq = ga.add(gb).mul(ga.sub(gb));
            assert_eq!(diff_sq, g_sq.sub(gb.square()), "G diff-of-squares mismatch");

            // 3. Canonical decode/round-trip on F and G (periodic)
            if (execs & 7) == 0 {
                let f_bytes = a.to_le_bytes();
                assert_eq!(F::from_le_bytes(&f_bytes), Some(a));
                assert_eq!(F::from_limbs(a_raw), Some(a));

                let mut bad_limbs = a_raw;
                let idx = (execs as usize / 8) % 5;
                bad_limbs[idx] = match ((execs / 40) % 4) as usize {
                    0 => P,
                    1 => P + 1,
                    2 => 0x8000_0000,
                    _ => u32::MAX,
                };
                assert_eq!(F::from_limbs(bad_limbs), None, "accepted non-canonical F limb");
                let mut bad_bytes = [0u8; 20];
                for (i, &l) in bad_limbs.iter().enumerate() {
                    bad_bytes[i * 4..(i + 1) * 4].copy_from_slice(&l.to_le_bytes());
                }
                assert_eq!(F::from_le_bytes(&bad_bytes), None, "accepted non-canonical F bytes");
                assert_eq!(F::from_le_bytes(&bad_bytes[..19]), None);

                let g_bytes = ga.to_le_bytes();
                assert_eq!(G::from_le_bytes(&g_bytes), Some(ga));
                let mut bad_g = g_bytes;
                let g_off = if (execs & 16) == 0 { idx * 4 } else { 20 + idx * 4 };
                bad_g[g_off..g_off + 4].copy_from_slice(&bad_limbs[idx].to_le_bytes());
                assert_eq!(G::from_le_bytes(&bad_g), None, "accepted non-canonical G bytes");
                assert_eq!(G::from_le_bytes(&g_bytes[..39]), None);
                cov.mark(10 + idx);
            }

            // 4. Heavier kernels: pow, sum_products, DenseDot, ScalarDot, inv, circle, samplers
            if (execs & 63) == 0 {
                // pow5 and arbitrary pow
                assert_eq!(a.pow5().0, ref_f_pow(a_raw, 5), "F::pow5 mismatch");
                let exp = (s_raw as u64) & 0x1ff;
                assert_eq!(a.pow(exp).0, ref_f_pow(a_raw, exp), "F::pow mismatch");

                // sum_products2/3/4 and prepared
                let sp2 = sum_products2([a, b], [c, d]);
                let ref_sp2 = ref_f_add(ref_f_mul(a_raw, c_raw), ref_f_mul(b_raw, d_raw));
                assert_eq!(sp2.0, ref_sp2, "sum_products2 mismatch");

                let sp3 = sum_products3([a, b, c], [d, a, b]);
                let ref_sp3 = ref_f_add(
                    ref_f_add(ref_f_mul(a_raw, d_raw), ref_f_mul(b_raw, a_raw)),
                    ref_f_mul(c_raw, b_raw),
                );
                assert_eq!(sp3.0, ref_sp3, "sum_products3 mismatch");
                let sp3p = sum_products3_prepared(
                    &[Prepared::new(a), Prepared::new(b), Prepared::new(c)],
                    &[d, a, b],
                );
                assert_eq!(sp3p.0, ref_sp3, "sum_products3_prepared mismatch");

                let sp4 = sum_products4([a, b, c, d], [d, c, b, a]);
                let ref_sp4 = ref_f_add(
                    ref_f_add(ref_f_mul(a_raw, d_raw), ref_f_mul(b_raw, c_raw)),
                    ref_f_add(ref_f_mul(c_raw, b_raw), ref_f_mul(d_raw, a_raw)),
                );
                assert_eq!(sp4.0, ref_sp4, "sum_products4 mismatch");

                // DenseDot & DenseDotGF & ScalarDot & m31_dot & pack_base4
                let mut dd = DenseDot::new();
                let mut dd_ref = [0u32; 5];
                let mut ddgf = DenseDotGF::new();
                let mut ddgf_ref = [[0u32; 5]; 2];
                for &(x, y) in &[(a, c), (b, d), (c, a), (d, b), (f_add, f_sub)] {
                    dd.push(x, y);
                    dd_ref = ref_f_add(dd_ref, ref_f_mul(x.0, y.0));
                    let gx = G::new(x, y);
                    ddgf.push(gx, y);
                    ddgf_ref = ref_g_add(ddgf_ref, ref_g_mul_f([x.0, y.0], y.0));
                }
                assert_eq!(dd.finish().0, dd_ref, "DenseDot mismatch");
                let gf_fin = ddgf.finish();
                assert_eq!([gf_fin.lo.0, gf_fin.hi.0], ddgf_ref, "DenseDotGF mismatch");

                let mut sd = ScalarDot::new();
                let mut sd_ref = [0u32; 5];
                let ms = [M31(s_raw), M31(a_raw[0]), M31(b_raw[0]), M31(c_raw[0])];
                let fs = [a, b, c, d];
                for i in 0..4 {
                    sd.push(fs[i], ms[i]);
                    sd_ref = ref_f_add(sd_ref, ref_f_mul_m31(fs[i].0, ms[i].0));
                }
                assert_eq!(sd.finish().0, sd_ref, "ScalarDot mismatch");
                assert_eq!(m31_dot(&fs, &ms).0, sd_ref, "m31_dot mismatch");
                let _ = pack_base4(&[a, b, c, d]);

                // m31_inv
                let mi = m31_inv(s);
                if s_raw == 0 {
                    assert_eq!(mi.0, 0);
                    cov.mark(20);
                } else {
                    assert_eq!(ref_mod(s_raw as i128 * mi.0 as i128), 1, "m31_inv mismatch");
                    cov.mark(21);
                }

                // F::try_inv / inv_f
                match a.try_inv() {
                    None => {
                        assert_eq!(a_raw, [0; 5], "try_inv returned None for nonzero F");
                        assert_eq!(inv_f(a), None);
                        inv_f_zero += 1;
                        cov.mark(22);
                    }
                    Some(ai) => {
                        check_canonical(ai);
                        assert_eq!(ref_f_mul(a_raw, ai.0), [1, 0, 0, 0, 0], "F::try_inv wrong");
                        assert_eq!(inv_f(a), Some(ai), "inv_f disagrees with try_inv");
                        inv_f_ok += 1;
                        cov.mark(23);
                    }
                }

                // G::try_inv
                match ga.try_inv() {
                    None => {
                        assert_eq!(ga_raw, [[0; 5]; 2], "G::try_inv returned None for nonzero G");
                        inv_g_zero += 1;
                        cov.mark(24);
                    }
                    Some(gi) => {
                        check_canonical_g(gi);
                        assert_eq!(
                            ref_g_mul(ga_raw, [gi.lo.0, gi.hi.0]),
                            [[1, 0, 0, 0, 0], [0; 5]],
                            "G::try_inv wrong"
                        );
                        inv_g_ok += 1;
                        cov.mark(25);
                    }
                }

                // Circle point map: rejects iff a in M31 (since 1+t^2 != 0 on F);
                // otherwise satisfies x^2 + y^2 == 1 and double_x_f == 2x^2 - 1.
                let in_m31 = (a_raw[1] | a_raw[2] | a_raw[3] | a_raw[4]) == 0;
                match circle_point_from_param_f(a) {
                    None => {
                        assert!(in_m31, "circle_point returned None for t outside M31");
                        circle_singular += 1;
                        cov.mark(26);
                    }
                    Some(pt) => {
                        assert!(!in_m31, "circle_point accepted base-subfield parameter t in M31");
                        check_canonical(pt.x);
                        check_canonical(pt.y);
                        let norm = pt.x.square().add(pt.y.square());
                        assert_eq!(norm, F::ONE, "circle point not on unit circle");
                        let dx = double_x_f(pt.x);
                        assert_eq!(dx, pt.x.square().double().sub(F::ONE), "double_x_f mismatch");
                        circle_ok += 1;
                        cov.mark(27);
                    }
                }

                // Samplers: canonical and gamma samplers never return zero
                let mut blk0 = [0u8; 32];
                let mut blk1 = [0u8; 32];
                blk0[..20].copy_from_slice(&a.to_le_bytes());
                blk0[20..].copy_from_slice(&b.to_le_bytes()[..12]);
                blk1[..20].copy_from_slice(&c.to_le_bytes());
                blk1[20..].copy_from_slice(&d.to_le_bytes()[..12]);
                let sf = ordinary_sample_f(&blk0);
                check_canonical(sf);
                let gf = gamma_sample_f(&blk0);
                check_canonical(gf);
                assert_ne!(gf, F::ZERO, "gamma_sample_f returned zero");
                let sg = ordinary_sample_g(&blk0, &blk1);
                check_canonical_g(sg);
                let gg = gamma_sample_g(&blk0, &blk1);
                check_canonical_g(gg);
                assert_ne!(gg, G::ZERO, "gamma_sample_g returned zero");
                cov.mark(28);
            }
            cov.mark(30);
        }));

        if res.is_err() {
            crashes += 1;
            let mut witness = Vec::with_capacity(84);
            witness.extend_from_slice(&F(a_raw).to_le_bytes());
            witness.extend_from_slice(&F(b_raw).to_le_bytes());
            witness.extend_from_slice(&F(c_raw).to_le_bytes());
            witness.extend_from_slice(&F(d_raw).to_le_bytes());
            witness.extend_from_slice(&s_raw.to_le_bytes());
            let _ = save_crash(&cfg.crash_dir, &format!("field_crash_{crashes}"), &witness);
            break;
        }
        execs += 1;
    }

    let elapsed = start.elapsed().as_secs_f64();
    let rate = if elapsed > 0.0 { execs as f64 / elapsed } else { 0.0 };
    let json = format!(
        "{{\n  \"target\": \"fuzz_field_fg\",\n  \"seed\": {},\n  \"execs\": {},\n  \"elapsed_secs\": {:.3},\n  \"execs_per_sec\": {:.1},\n  \"corpus_f_elements\": {},\n  \"coverage_buckets_hit\": {},\n  \"coverage_buckets_total\": {},\n  \"inv_f_zero\": {},\n  \"inv_f_ok\": {},\n  \"inv_g_zero\": {},\n  \"inv_g_ok\": {},\n  \"circle_ok\": {},\n  \"circle_singular\": {},\n  \"crashes\": {}\n}}\n",
        cfg.seed,
        execs,
        elapsed,
        rate,
        seed_fs.len(),
        cov.hit_count(),
        cov.total(),
        inv_f_zero,
        inv_f_ok,
        inv_g_zero,
        inv_g_ok,
        circle_ok,
        circle_singular,
        crashes
    );
    if let Some(path) = cfg.json_out {
        std::fs::write(&path, &json).expect("write json");
    }
    print!("{json}");
    if crashes > 0 {
        std::process::exit(1);
    }
}
