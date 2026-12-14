use aspis_core::{
    digest::LegacyHashFn,
    field::{M31, WideExact as E},
};
use aspis_prover::{r0_fixture, HOST_HASH};
use aspis_r1_cost_probe::{
    compact, mask_five, sampler,
    verifier::{Prepared, View},
    weights::PointWeights,
};

fn main() {
    assert!(!cfg!(debug_assertions));
    // Also verify the unconditional symbolic rank result at degenerate points alpha = 0 and alpha in K^10.
    let r_zero = mask_five::round_ranks(&[E::ZERO; 10]);
    assert_eq!(r_zero, [542, 4, 544], "degenerate alpha=0 failed: {r_zero:?}");
    let alpha_k: [E; 10] = core::array::from_fn(|i| {
        E::from_limbs([1 + i as u32, 3 + i as u32, 7 + i as u32, 11 + i as u32, 0, 0, 0, 0])
            .unwrap()
    });
    let r_k = mask_five::round_ranks(&alpha_k);
    assert_eq!(r_k, [542, 4, 544], "degenerate alpha in K^10 failed: {r_k:?}");
    eprintln!(
        "degenerate checks: alpha=0 -> {:?} (cond {}), alpha in K^10 -> {:?} (cond {})",
        r_zero,
        r_zero[2] - r_zero[1],
        r_k,
        r_k[2] - r_k[1]
    );

    println!("case,spare,selected,active,mask_freedom,conditioned_round_dim,guard");
    for name in ["withdrawal", "transfer"] {
        let f = r0_fixture::prepare_with_fee(name == "withdrawal", 37);
        let bytes = std::fs::read(format!("fix2-{name}.compact")).unwrap();
        let mut semantic = vec![0; compact::LOGICAL_SEMANTIC];
        compact::expand_semantic(&bytes[compact::OFF_SEMANTIC..compact::OFF_Y1], &mut semantic)
            .unwrap();
        let y1 = bytes[compact::OFF_Y1..compact::OFF_INACTIVE].to_vec();
        let v = View {
            variant: aspis_r1_cost_probe::transport::Variant::S2,
            semantic: &semantic,
            y1: &y1,
            inactive: E::from_le_bytes(&bytes[compact::OFF_INACTIVE..compact::OFF_INACTIVE + 32])
                .unwrap(),
            round0: &bytes[compact::OFF_ROUND0..compact::OFF_FOLDED_ROOT],
            folded_root: Some(
                bytes[compact::OFF_FOLDED_ROOT..compact::OFF_FOLDED_ROOT + 32]
                    .try_into()
                    .unwrap(),
            ),
            round1: &bytes[compact::OFF_ROUND1..compact::OFF_FINAL],
            final_message: &bytes[compact::OFF_FINAL..compact::OFF_OPENINGS],
            query_bytes: &[],
        };
        let mut g = [E::ZERO; 29];
        let p = Prepared::from_point(f.public(), &v, LegacyHashFn(HOST_HASH), &mut g).unwrap();
        mask_five::check_compact(f.public(), &bytes, LegacyHashFn(HOST_HASH))
            .expect("repaired fixture must pass mask_five guard");
        let point = **p.point_alpha.as_ref().unwrap();
        let wide_z = p.wide_z.unwrap();
        for case in 0..5 {
            let mut n = 0u64;
            let mut draw = || {
                n += 1;
                HOST_HASH(&[
                    b"mask-five-repaired-random",
                    name.as_bytes(),
                    &(case as u64).to_le_bytes(),
                    &n.to_le_bytes(),
                ])
            };
            let x = if case == 0 {
                point
            } else {
                core::array::from_fn(|_| {
                    let [a, b, c, d, e, _, _, _] = sampler::ordinary_sample(&draw()).to_limbs();
                    E::from_limbs([a % (1 << 29), (1 << 29) + b % (1 << 30), c, d, e % (1 << 29), 0, 0, 0])
                        .unwrap()
                })
            };
            let z = if case == 0 {
                wide_z
            } else {
                [
                    sampler::wide_circle_sample(LegacyHashFn(HOST_HASH), &draw())
                        .unwrap()
                        .0,
                    sampler::wide_circle_sample(LegacyHashFn(HOST_HASH), &draw())
                        .unwrap()
                        .0,
                ]
            };
            let w = PointWeights::new(x, &z).unwrap();
            let gamma = if case == 0 {
                p.gamma
            } else {
                sampler::gamma_sample(&draw())
            };
            let kappa = if case == 0 {
                p.kappa
            } else {
                sampler::ordinary_sample(&draw())
            };
            let alpha = if case == 0 {
                p.alpha
            } else {
                [
                    sampler::ordinary_sample(&draw()),
                    sampler::ordinary_sample(&draw()),
                ]
            };
            let queries = if case == 0 {
                p.queries
            } else {
                core::array::from_fn(|i| {
                    let h = draw();
                    let u = u32::from_le_bytes(h[..4].try_into().unwrap()) & ((1 << 24) - 1);
                    (u / 17 * 17 + i as u32) % (1 << 24)
                })
            };
            if case == 0 {
                let r = mask_five::round_ranks(&x);
                assert_eq!(r, [542, 4, 544]);
                eprintln!(
                    "{name} initial+all-rounds rank {}, separate-terminals rank {}, stacked rank {}, conditioned rank {}",
                    r[0],
                    r[1],
                    r[2],
                    r[2] - r[1]
                );
            }
            let r = mask_five::ranks(&w, &w.materialize(kappa), gamma, alpha, &queries);
            let freedom = 562 + r[0] - r[1];
            let cond = freedom - 18;
            println!(
                "{name}-{case},{},{},{},{},{},{}",
                r[0],
                r[1],
                r[2],
                freedom,
                cond,
                mask_five::hiding_rank(r)
            );
            assert!(mask_five::hiding_rank(r), "case {name}-{case} failed: {r:?}");
        }
    }
    let _ = compact::MAX_PROOF;
    let _ = M31::ONE;
}
