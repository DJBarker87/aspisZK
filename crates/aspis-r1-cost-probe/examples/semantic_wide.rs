// Verify the experimental sumcheck and exercise every upper half of its ten rows.
use aspis_core::digest::LegacyHashFn;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::verifier::candidate::one_tx::verify_unobserved;
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_terminal_statement_v1 as decode,
    POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES as N,
};
fn main() {
    let bytes = std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let (public, proof) = bytes.split_at(N);
    assert_eq!(proof.len(), 100_891);
    let statement = decode(public).unwrap();
    let check =
        |p: &[u8]| verify_unobserved(statement.semantic_public(), p, LegacyHashFn(HOST_HASH));
    check(proof).expect("original proof");
    use aspis_core::{
        field::{WideExact as E, CM31, M31, QM31 as K},
        Digest32,
    };
    use aspis_r1_cost_probe::{compact, r1_semantic, r1_wire};
    let mut logical = vec![0; compact::LOGICAL_SEMANTIC];
    compact::expand_semantic(&proof[compact::OFF_SEMANTIC..compact::OFF_Y1], &mut logical).unwrap();
    let prefix = r1_wire::Prefix::parse(&logical).unwrap();
    let hash = LegacyHashFn(HOST_HASH);
    let public = statement.semantic_public();
    let sem = r1_semantic::verify(public, &logical, hash).unwrap();
    let bytes = public.public_bytes().unwrap();
    let mut state = hash.digest(&[
        r1_wire::DOMAIN,
        b"v2-sem12",
        &[0],
        &(bytes.len() as u32).to_le_bytes(),
        &bytes,
        &logical[..32],
    ]);
    let mut wide = [E::ZERO; 12];
    for row in 0..=24 {
        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], prefix.record(row).unwrap()]);
        let x = aspis_core::r0_transcript::ordinary_sample(&hash.digest(&[&absorbed, &[1]]));
        state = hash.digest(&[&absorbed, &[2]]);
        if (3..=14).contains(&row) {
            assert_ne!(x.c1(), K::ZERO);
            wide[(row - 3) as usize] = x;
        }
        if row >= 15 {
            let i = (row - 15) as usize;
            assert_eq!(sem.alpha[i], x.c0());
            let coeffs = r1_wire::decode_values::<28>(row, prefix.payload(row).unwrap()).unwrap();
            let evaluate = |at: E| coeffs.iter().rev().fold(E::ZERO, |a, &b| a.mul(at).add(b));
            assert_eq!(
                sem.round_checks[i][0],
                evaluate(E::ZERO).add(evaluate(E::ONE))
            );
            assert_eq!(sem.round_checks[i][2], evaluate(E::from_qm31(x.c0())));
        }
    }
    assert_eq!(state, sem.state_before_z0);
    // Set each wide challenge to a + t b. At fixed alpha the ten equality
    // factors have degree one each. The separate mu term has degree two.
    let base = |i| K::from_cm31(CM31::from_m31(M31(i)));
    let v = E::new(K::ZERO, K::ONE);
    let mut result = E::ZERO;
    for i in 0..=10 {
        let at = |x: E| x.c0().add(base(i).mul(x.c1()));
        let mut c = sem.challenges;
        c.zc = core::array::from_fn(|j| at(wide[j]));
        c.mu = at(wide[10]);
        let value = public.terminal_qm31(&sem.claims, &sem.alpha, &c).unwrap();
        let mut term = E::from_qm31(value);
        for j in 0..=10 {
            if i != j {
                term = term
                    .mul(v.sub(E::from_qm31(base(j))))
                    .mul(E::from_qm31(base(i).sub(base(j))).try_inv().unwrap());
            }
        }
        result = result.add(term);
    }
    assert_eq!(result, sem.terminal);
    let mask = aspis_core::state_only_hiding::state_only_selected_mask_value(
        &core::array::from_fn(|i| sem.claims[0][i]),
        &core::array::from_fn(|i| sem.claims[0][16 + i]),
        sem.claims[0][27],
        &sem.alpha,
    );
    assert_eq!(
        result
            .mul(wide[11])
            .add(E::from_qm31(mask.add(sem.extra[28]))),
        sem.masked_terminal
    );
    // Header, C1 root, 15 frames including C2 and the compact mask sum.
    let mut at = 16 + 32 + 15 * 5 + 32 + 16;
    let mut changed = proof.to_vec();
    let mut nonzero = 0;
    for _ in 0..10 {
        assert_eq!(proof[at], 2);
        at += 5;
        let row = &proof[at..at + 28 * 32];
        let count = row
            .chunks_exact(32)
            .filter(|x| x[16..].iter().any(|&b| b != 0))
            .count();
        assert!(count > 0);
        nonzero += count;
        let high = at + 16;
        changed[high] ^= 1;
        assert!(check(&changed).is_err());
        changed[high..high + 4].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
        assert!(check(&changed).is_err());
        changed[high..high + 4].copy_from_slice(&proof[high..high + 4]);
        at += 28 * 32;
    }
    println!("Accepted proof with {nonzero} nonzero upper halves. Rejected 20 changes.");
}
