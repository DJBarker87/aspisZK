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
    assert_eq!(proof.len(), 100_907);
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
        b"v2-copy-tail",
        &[0],
        &(bytes.len() as u32).to_le_bytes(),
        &bytes,
        &logical[..32],
    ]);
    let mut wide = [E::ZERO; 15];
    for row in 0..=24 {
        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], prefix.record(row).unwrap()]);
        let x = aspis_core::r0_transcript::ordinary_sample(&hash.digest(&[&absorbed, &[1]]));
        state = hash.digest(&[&absorbed, &[2]]);
        if row<2 {
            assert_eq!(x.c0(),if row==0 {sem.challenges.lambda} else {sem.challenges.chi});
            assert_ne!(x.c0(),x.c1());
            wide[13+row as usize]=x;
        }
        if row==2 {
            assert_eq!(x.c0(),sem.challenges.theta);
            assert_ne!(x.c0(),x.c1());
            wide[12]=x;
        }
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

    let claims=sem.claims.map(|r|r.map(E::from_qm31));
    let alpha=sem.alpha.map(E::from_qm31);
    let expected=public.terminal_v2(&sem.claims,&sem.alpha,&sem.challenges,&wide).unwrap();
    assert_eq!(public.terminal_point(&claims,&alpha,&wide).unwrap(),expected);
    let lift=|i|K::from_cm31(CM31::from_m31(M31(i)));
    let mut seed=0x9354_7777_c464_27bfu64;
    let mut draw=||{
        seed ^= seed<<13;
        seed ^= seed>>7;
        seed ^= seed<<17;
        (seed as u32)%2147483647
    };
    // Restrict the multivariate terminal to a line through E. Recover its
    // value at v from evaluations of the original implementation over K.
    const SAMPLES:usize=301;
    for case in 0..3 {
        let x:[E;10]=core::array::from_fn(|_| {
            let [a,b,z,w,c]=core::array::from_fn(|_| draw());
            E::from_limbs([a%(1<<29),(1<<29)+b%(1<<30),z,w,c%(1<<29),0,0,0]).unwrap()
        });
        let y:[[E;29];3]=core::array::from_fn(|_|core::array::from_fn(|_| E::from_limbs(core::array::from_fn(|_|draw())).unwrap()));
        use aspis_r1_cost_probe::weights::{PointWeights,PERM,QUARTER};
        let weights=PointWeights::new(x,&sem.z).unwrap();
        let f=[wide[0],wide[1]];
        let kappa=wide[2];
        let raw=weights.materialize(kappa);
        let r=core::array::from_fn(|i|wide[3+i]);
        let mut direct=E::ZERO;
        for j in 0..1024 {
            let mut term=raw[j].mul_m31(QUARTER.mul(QUARTER))
                .mul(f[0].pow(PERM[j&3] as u64)).mul(f[1].pow(PERM[(j>>2)&3] as u64));
            for i in 0..6 {
                term=term.mul(if j&(16<<i)==0 {E::ONE.sub(r[i])} else {r[i]});
            }
            direct=direct.add(term);
        }
        assert_eq!(direct,weights.mle_at(f,kappa,r).unwrap());
        let actual=public.terminal_point(&y,&x,&wide).unwrap();
        let mut result=E::ZERO;
        for i in 0..SAMPLES {
            let at=|a:E|a.c0().add(a.c1().mul_m31(M31(i as u32)));
            let value=public.terminal_v2(&y.map(|r|r.map(at)),&x.map(at),&sem.challenges,&wide).unwrap();
            let mut num=E::ONE;
            let mut den=M31::ONE;
            for j in 0..SAMPLES {
                if j!=i {
                    num=num.mul(E::V.sub(E::from_qm31(lift(j as u32))));
                    den=den.mul(M31(i as u32).sub(M31(j as u32)));
                }
            }
            result=result.add(num.mul(value).mul_m31(den.inv()));
        }
        assert_eq!(actual,result,"case {case}");
    }
    println!("Folded weights matched dense evaluation. Terminal matched the fixture and three interpolated E evaluations");
}
