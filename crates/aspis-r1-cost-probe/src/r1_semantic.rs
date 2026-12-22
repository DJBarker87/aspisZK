//! UNPROVED COST PROBE. P2 semantic layer in K plus the specified D14 tail.
use crate::r1_wire::{self as wire, Challenges, Error, Prefix, SemanticTranscript};
use alloc::boxed::Box;
use aspis_core::field::WideExact as E;
use aspis_core::{Digest32, circle::SecureCirclePoint, field::QM31};
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;

pub struct Verified<H: Digest32> {
    pub roots: [[u8; 32]; 2],
    pub challenges: Challenges,
    pub alpha: [QM31; 10],
    pub claims: Box<[[QM31; 29]; 3]>,
    pub extra: [QM31; 29],
    pub before_z1: [QM31; 29],
    pub state_before_z0: [u8; 32],
    pub z: [SecureCirclePoint; 2],
    pub transcript: SemanticTranscript<H>,
    #[cfg(feature = "prover")]
    pub round_checks: [[E; 3]; 10],
    #[cfg(feature = "prover")]
    pub terminal: E,
    #[cfg(feature = "prover")]
    pub masked_terminal: E,
}

pub fn decode<const N: usize>(row: u8, bytes: &[u8]) -> Result<[QM31; N], Error> {
    if bytes.len() != N * 32 {
        return Err(Error::Length { row });
    }
    let mut out = [QM31::ZERO; N];
    for (value, part) in bytes.chunks_exact(32).enumerate() {
        // Parse has already asserted c1 == 0. Retain the assertion in this
        // public helper as well, so callers cannot accidentally truncate E.
        if part[16..].iter().any(|&b| b != 0) {
            return Err(Error::NonCanonical { row, value });
        }
        out[value] = QM31::from_le_bytes(&part[..16]).ok_or(Error::NonCanonical { row, value })?;
    }
    Ok(out)
}

#[inline(never)]
fn claims(prefix: &Prefix<'_>) -> Result<Box<[[QM31; 29]; 3]>, Error> {
    let record = prefix.validated_record(25)?;
    let out = aspis_core::r0::heap::filled(3, [QM31::ZERO; 29])
        .map_err(|_| Error::Allocation)?;
    let mut out: Box<[[QM31; 29]; 3]> = out
        .into_boxed_slice()
        .try_into()
        .map_err(|_| Error::Allocation)?;
    out[0] = record.decode_k::<29>(0)?;
    out[1] = record.decode_k::<29>(29)?;
    out[2] = record.decode_k::<29>(58)?;
    Ok(out)
}

#[cfg(test)]
mod claims_tests {
    use super::*;
    /// The pinned form of `claims` (raw-pointer initialisation in a loop), verbatim, as the oracle.
    fn claims_pinned(prefix: &Prefix<'_>) -> Result<Box<[[QM31; 29]; 3]>, Error> {
        let record = prefix.validated_record(25)?;
        let mut out =
            aspis_core::r0::heap::uninit::<[[QM31; 29]; 3]>().map_err(|_| Error::Allocation)?;
        unsafe {
            for p in 0..3 {
                out.as_mut_ptr()
                    .cast::<[QM31; 29]>()
                    .add(p)
                    .write(record.decode_k::<29>(p * 29)?);
            }
            Ok(out.assume_init())
        }
    }
    /// On the semantic prefix of each saved proof (expanded as the verifier expands it) the two forms agree.
    #[test]
    fn claims_equals_the_pinned_form_on_the_saved_proofs() {
        macro_rules! proof {
            ($name:literal) => {
                include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/relayer-v2/", $name, "/r1-s2-proof.bin")) as &[u8]
            };
        }
        let mut compared = 0;
        for (name, proof) in [("transfer-13", proof!("transfer-13")), ("transfer-255", proof!("transfer-255")), ("transfer-1023", proof!("transfer-1023")), ("withdrawal-13", proof!("withdrawal-13")), ("withdrawal-255", proof!("withdrawal-255")), ("withdrawal-1023", proof!("withdrawal-1023"))] {
            let mut semantic = alloc::vec![0u8; crate::compact::LOGICAL_SEMANTIC];
            crate::compact::expand_semantic(&proof[crate::compact::OFF_SEMANTIC..crate::compact::OFF_Y1], &mut semantic).unwrap();
            let prefix = match Prefix::parse(&semantic) { Ok(p) => p, Err(_) => panic!("{name}: prefix") };
            assert!(claims(&prefix).map(|b| *b) == claims_pinned(&prefix).map(|b| *b), "{name}");
            assert!(claims(&prefix).is_ok(), "{name}");
            compared += 1;
        }
        assert_eq!(compared, 6);
    }
}

#[inline(never)]
pub fn verify<H: Digest32>(public: Public<'_>, bytes: &[u8], hash: H) -> Result<Verified<H>, Error> {
    verify_observed(public, bytes, hash, None)
}

#[inline(always)]
pub fn public_transcript<H: Digest32>(
    public: Public<'_>,
    hash: H,
    c1_root: &[u8; 32],
) -> Result<SemanticTranscript<H>, Error> {
    SemanticTranscript::new(
        hash,
        &public.public_bytes().map_err(|_| Error::Public)?,
        c1_root,
    )
}

fn mark(obs: crate::verifier::Observer, i: u8) {
    #[cfg(feature="detail-phases")]
    if let Some(f)=obs {f(crate::verifier::Phase::SemanticPart(i));}
    #[cfg(not(feature="detail-phases"))]
    let _=(obs,i);
}

#[cfg(not(feature = "lazy-boundary"))]
fn semantic_boundary(polynomial: &[QM31; 28]) -> QM31 {
        let mut boundary = polynomial[0]; let mut i = 0; while i < 28 { boundary = boundary.add(polynomial[i]); i += 1; }
    boundary
}
/// Aspis new gate (replaces the pinned `semantic_boundary` when `lazy-boundary` is on); equality with the pinned function is owed.
#[cfg(feature = "lazy-boundary")]
fn semantic_boundary(polynomial: &[QM31; 28]) -> QM31 {
    // The deployed form (`lazy-boundary` is on in the deployed verifier build): the same sum
    // `p[0] + (p[0] + ... + p[27])` with one reduction per limb. The 29
    // canonical limbs sum below 2^36.
    use aspis_core::field::{CM31, M31};
    let first = polynomial[0];
    let mut sums = [u64::from(first.c0.a.0), u64::from(first.c0.b.0), u64::from(first.c1.a.0), u64::from(first.c1.b.0)];
    let mut i = 0;
    while i < 28 {
        let c = &polynomial[i];
        sums[0] += u64::from(c.c0.a.0);
        sums[1] += u64::from(c.c0.b.0);
        sums[2] += u64::from(c.c1.a.0);
        sums[3] += u64::from(c.c1.b.0);
        i += 1;
    }
    QM31 {
        c0: CM31 { a: M31::reduce_u64(sums[0]), b: M31::reduce_u64(sums[1]) },
        c1: CM31 { a: M31::reduce_u64(sums[2]), b: M31::reduce_u64(sums[3]) },
    }
}

#[cfg(test)]
mod lazy_boundary_tests {
    use super::*;
    use aspis_core::field::{CM31, M31, P};

    /// E8: with `lazy-boundary` on, the lazy sum against the pinned
    /// fold; with it off, the pinned fold against itself.
    #[test]
    fn boundary_sum_equals_the_pinned_fold() {
        let mut state = 0x6a09_e667_f3bc_c908u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for case in 0..2_000usize {
            let mut limb = || match case % 4 {
                0 => 0,
                1 => P - 1,
                2 => 1,
                _ => (next() % u64::from(P)) as u32,
            };
            let polynomial: [QM31; 28] = core::array::from_fn(|_| QM31 {
                c0: CM31 { a: M31(limb()), b: M31(limb()) },
                c1: CM31 { a: M31(limb()), b: M31(limb()) },
            });
            let pinned = polynomial.iter().copied().fold(polynomial[0], QM31::add);
            assert_eq!(semantic_boundary(&polynomial), pinned, "case {case}");
        }
    }
}


#[inline(never)]
fn wide_round(row:u8, bytes:&[u8], running:E, alpha:QM31)->Result<E,Error>{
    // The caller has a validated record. Load each limb once in Horner order.
    let mut p = [[0u64;8];28];
    let mut sums = [0u64;8];
    for (i, b) in bytes.chunks_exact(32).enumerate() {
        let load = |at:usize| u32::from_le_bytes(b[at..at+4].try_into().unwrap()) as u64;
        p[i] = [load(0),load(4),load(16),load(20),load(8),load(12),load(24),load(28)];
        for k in 0..8 { sums[k] += p[i][k]; }
    }
    let order = |q:E| {
        let [a,b,c,d,e,f,g,h] = q.to_limbs();
        [a,b,e,f,c,d,g,h].map(u64::from)
    };
    let want = order(running);
    for k in 0..8 {
        if aspis_core::field::M31::reduce_u64(sums[k]+p[0][k]).0 as u64 != want[k] {
            return Err(Error::Boundary {round:(row-15) as usize});
        }
    }
    let [a,b,e,f,c,d,g,h] = horner_k(alpha, &p);
    E::from_limbs([a,b,c,d,e,f,g,h].map(|x|x as u32)).ok_or(Error::Public)
}

#[cfg(not(feature = "prover"))]
fn semantic_round<H: Digest32>(prefix: &Prefix<'_>, mut transcript: SemanticTranscript<H>, mut alpha: [QM31; 10], mut running: E, round: usize) -> Result<(E, [QM31; 10], SemanticTranscript<H>), Error> {
        let row = 15 + round as u8;
        let record = prefix.validated_record(row)?;
        alpha[round] = transcript.semantic_validated(record)?;
        let value = wide_round(row,record.payload(),running,alpha[round])?;
        #[cfg(feature = "prover")]
        {
            round_checks[round] = [running, running, value];
        }
        running = value;
    Ok((running, alpha, transcript))
}

#[cfg(feature = "prover")]
fn semantic_round<H: Digest32>(prefix: &Prefix<'_>, mut transcript: SemanticTranscript<H>, mut alpha: [QM31; 10], mut running: E, round: usize, mut round_checks: [[E; 3]; 10]) -> Result<(E, [QM31; 10], SemanticTranscript<H>, [[E; 3]; 10]), Error> {
        let row = 15 + round as u8;
        let record = prefix.validated_record(row)?;
        alpha[round] = transcript.semantic_validated(record)?;
        let value = wide_round(row,record.payload(),running,alpha[round])?;
        #[cfg(feature = "prover")]
        {
            round_checks[round] = [running, running, value];
        }
        running = value;
    Ok((running, alpha, transcript, round_checks))
}

#[cfg(not(feature = "prover"))]
#[inline(never)]
fn semantic_rounds<H: Digest32>(prefix: &Prefix<'_>, mut transcript: SemanticTranscript<H>) -> Result<(E, [QM31; 10], SemanticTranscript<H>), Error> {
    let mut running = wire::decode_values::<1>(14,prefix.validated_record(14)?.payload())?[0];
    let mut alpha = [QM31::ZERO; 10];
    #[cfg(feature = "prover")]
    let mut round_checks = [[E::ZERO; 3]; 10];
    {
        let round = 0usize;
        (running, alpha, transcript) = semantic_round(prefix, transcript, alpha, running, round)?;
    }
    {
        let round = 1usize;
        (running, alpha, transcript) = semantic_round(prefix, transcript, alpha, running, round)?;
    }
    {
        let round = 2usize;
        (running, alpha, transcript) = semantic_round(prefix, transcript, alpha, running, round)?;
    }
    {
        let round = 3usize;
        (running, alpha, transcript) = semantic_round(prefix, transcript, alpha, running, round)?;
    }
    {
        let round = 4usize;
        (running, alpha, transcript) = semantic_round(prefix, transcript, alpha, running, round)?;
    }
    {
        let round = 5usize;
        (running, alpha, transcript) = semantic_round(prefix, transcript, alpha, running, round)?;
    }
    {
        let round = 6usize;
        (running, alpha, transcript) = semantic_round(prefix, transcript, alpha, running, round)?;
    }
    {
        let round = 7usize;
        (running, alpha, transcript) = semantic_round(prefix, transcript, alpha, running, round)?;
    }
    {
        let round = 8usize;
        (running, alpha, transcript) = semantic_round(prefix, transcript, alpha, running, round)?;
    }
    {
        let round = 9usize;
        (running, alpha, transcript) = semantic_round(prefix, transcript, alpha, running, round)?;
    }
    Ok((running, alpha, transcript))
}

#[cfg(feature = "prover")]
#[inline(never)]
fn semantic_rounds<H: Digest32>(prefix: &Prefix<'_>, mut transcript: SemanticTranscript<H>) -> Result<(E, [QM31; 10], SemanticTranscript<H>, [[E; 3]; 10]), Error> {
    let mut running = wire::decode_values::<1>(14,prefix.validated_record(14)?.payload())?[0];
    let mut alpha = [QM31::ZERO; 10];
    #[cfg(feature = "prover")]
    let mut round_checks = [[E::ZERO; 3]; 10];
    {
        let round = 0usize;
        (running, alpha, transcript, round_checks) = semantic_round(prefix, transcript, alpha, running, round, round_checks)?;
    }
    {
        let round = 1usize;
        (running, alpha, transcript, round_checks) = semantic_round(prefix, transcript, alpha, running, round, round_checks)?;
    }
    {
        let round = 2usize;
        (running, alpha, transcript, round_checks) = semantic_round(prefix, transcript, alpha, running, round, round_checks)?;
    }
    {
        let round = 3usize;
        (running, alpha, transcript, round_checks) = semantic_round(prefix, transcript, alpha, running, round, round_checks)?;
    }
    {
        let round = 4usize;
        (running, alpha, transcript, round_checks) = semantic_round(prefix, transcript, alpha, running, round, round_checks)?;
    }
    {
        let round = 5usize;
        (running, alpha, transcript, round_checks) = semantic_round(prefix, transcript, alpha, running, round, round_checks)?;
    }
    {
        let round = 6usize;
        (running, alpha, transcript, round_checks) = semantic_round(prefix, transcript, alpha, running, round, round_checks)?;
    }
    {
        let round = 7usize;
        (running, alpha, transcript, round_checks) = semantic_round(prefix, transcript, alpha, running, round, round_checks)?;
    }
    {
        let round = 8usize;
        (running, alpha, transcript, round_checks) = semantic_round(prefix, transcript, alpha, running, round, round_checks)?;
    }
    {
        let round = 9usize;
        (running, alpha, transcript, round_checks) = semantic_round(prefix, transcript, alpha, running, round, round_checks)?;
    }
    Ok((running, alpha, transcript, round_checks))
}

#[inline(never)]
fn verify_finish<H: Digest32>(public: Public<'_>, prefix: Prefix<'_>, transcript: SemanticTranscript<H>, challenges: Challenges, obs: crate::verifier::Observer) -> Result<Verified<H>, Error> {
    #[cfg(not(feature = "prover"))]
    let (running, alpha, mut transcript) = semantic_rounds(&prefix, transcript)?;
    #[cfg(feature = "prover")]
    let (running, alpha, mut transcript, round_checks) = semantic_rounds(&prefix, transcript)?;
    mark(obs, 2);
    let claims = claims(&prefix)?;
    let original_challenges = aspis_core::state_only_prefix::r0::Challenges {
        lambda: challenges.lambda,
        chi: challenges.chi,
        theta: challenges.theta,
        zc: challenges.zc,
        mu: challenges.mu,
        eta: challenges.eta,
    };
    let terminal = public
        .terminal_v2(&claims, &alpha, &original_challenges, &transcript.wide)
        .map_err(|_| Error::Public)?;
    mark(obs, 3);
    let extra = prefix.validated_record(25)?.decode_k::<29>(87)?;
    let masked_terminal = E::new(extra[28],extra[27]).add(transcript.wide[11].mul(terminal));
    if running != masked_terminal {
        return Err(Error::Terminal);
    }
    mark(obs, 4);
    let state_before_z0 = transcript.state();
    let z0 = transcript.circle_validated(prefix.validated_record(25)?)?;
    let before_z1 = prefix.validated_record(26)?.decode_k::<29>(0)?;
    let z1 = transcript.circle_validated(prefix.validated_record(26)?)?;
    mark(obs, 5);
    #[cfg(feature = "prover")]
    {
        for (i, x) in [z0.x, z0.y, z1.x, z1.y].into_iter().enumerate() {
            crate::trace::value(3, i, aspis_core::field::WideExact::from_qm31(x));
        }
        for (i, x) in challenges.with_alphas(&alpha).into_iter().enumerate() {
            crate::trace::value(0, i, x);
        }
        for (i, row) in round_checks.iter().enumerate() {
            for (j, x) in row.iter().enumerate() {
                crate::trace::value(1, 3 * i + j, *x);
            }
        }
        crate::trace::value(2, 0, terminal);
        crate::trace::value(
            2,
            1,
            masked_terminal,
        );
    }
    if z0 == z1 {
        return Err(Error::EqualCirclePoints);
    }
    Ok(Verified {
        roots: [*prefix.c1_root, prefix.payload(2)?.try_into().unwrap()],
        challenges,
        alpha,
        claims,
        extra,
        before_z1,
        state_before_z0,
        z: [z0, z1],
        transcript,
        #[cfg(feature = "prover")]
        round_checks,
        #[cfg(feature = "prover")]
        terminal,
        #[cfg(feature = "prover")]
        masked_terminal,
    })
}

#[inline(never)]
pub fn verify_observed<H: Digest32>(public: Public<'_>, bytes: &[u8], hash: H, obs: crate::verifier::Observer) -> Result<Verified<H>, Error> {
    let prefix = Prefix::parse(bytes)?;
    mark(obs, 0);
    let mut transcript = public_transcript(public, hash, prefix.c1_root)?;
    let challenges = wire::begin(&prefix, &mut transcript)?;
    mark(obs, 1);
    verify_finish(public, prefix, transcript, challenges, obs)
}

/// Aspis entry (new gate): `verify_observed` without the observer parameter. The same calls in the same
/// order; the shared functions (`Prefix::parse`, `public_transcript`, `begin`) are called unchanged.
#[inline(never)]
pub fn verify_unobserved<H: Digest32>(public: Public<'_>, bytes: &[u8], hash: H) -> Result<Verified<H>, Error> {
    let prefix = Prefix::parse(bytes)?;
    let mut transcript = public_transcript(public, hash, prefix.c1_root)?;
    let challenges = wire::begin(&prefix, &mut transcript)?;
    verify_finish_unobserved(public, prefix, transcript, challenges)
}

/// Aspis form of `verify_finish` (new gate): the same body without the observer parameter and its four marks.
#[inline(never)]
fn verify_finish_unobserved<H: Digest32>(public: Public<'_>, prefix: Prefix<'_>, transcript: SemanticTranscript<H>, challenges: Challenges) -> Result<Verified<H>, Error> {
    #[cfg(not(feature = "prover"))]
    let (running, alpha, mut transcript) = semantic_rounds(&prefix, transcript)?;
    #[cfg(feature = "prover")]
    let (running, alpha, mut transcript, round_checks) = semantic_rounds(&prefix, transcript)?;
    let claims = claims(&prefix)?;
    let original_challenges = aspis_core::state_only_prefix::r0::Challenges {
        lambda: challenges.lambda,
        chi: challenges.chi,
        theta: challenges.theta,
        zc: challenges.zc,
        mu: challenges.mu,
        eta: challenges.eta,
    };
    let terminal = public
        .terminal_v2(&claims, &alpha, &original_challenges, &transcript.wide)
        .map_err(|_| Error::Public)?;
    let extra = prefix.validated_record(25)?.decode_k::<29>(87)?;
    let masked_terminal = E::new(extra[28],extra[27]).add(transcript.wide[11].mul(terminal));
    if running != masked_terminal {
        return Err(Error::Terminal);
    }
    let state_before_z0 = transcript.state();
    let z0 = transcript.circle_validated(prefix.validated_record(25)?)?;
    let before_z1 = prefix.validated_record(26)?.decode_k::<29>(0)?;
    let z1 = transcript.circle_validated(prefix.validated_record(26)?)?;
    #[cfg(all(feature = "prover", feature = "trace"))]
    {
        for (i, x) in [z0.x, z0.y, z1.x, z1.y].into_iter().enumerate() {
            crate::trace::value(3, i, aspis_core::field::WideExact::from_qm31(x));
        }
        for (i, x) in challenges.with_alphas(&alpha).into_iter().enumerate() {
            crate::trace::value(0, i, x);
        }
        for (i, row) in round_checks.iter().enumerate() {
            for (j, x) in row.iter().enumerate() {
                crate::trace::value(1, 3 * i + j, *x);
            }
        }
        crate::trace::value(2, 0, terminal);
        crate::trace::value(
            2,
            1,
            masked_terminal,
        );
    }
    if z0 == z1 {
        return Err(Error::EqualCirclePoints);
    }
    Ok(Verified {
        roots: [*prefix.c1_root, prefix.payload(2)?.try_into().unwrap()],
        challenges,
        alpha,
        claims,
        extra,
        before_z1,
        state_before_z0,
        z: [z0, z1],
        transcript,
        #[cfg(feature = "prover")]
        round_checks,
        #[cfg(feature = "prover")]
        terminal,
        #[cfg(feature = "prover")]
        masked_terminal,
    })
}

#[cfg(all(test, not(feature = "lazy-boundary"), not(feature = "lazy-horner")))]
mod publication_default_pins {
    use super::*;
pub(super) fn semantic_boundary_pinned(polynomial: &[QM31; 28]) -> QM31 {
        let boundary = polynomial.iter().copied().fold(polynomial[0], QM31::add);
    boundary
}
pub(super) fn semantic_value_pinned(polynomial: &[QM31; 28], alpha: &[QM31; 10], round: usize) -> QM31 {
        let value = polynomial
            .iter()
            .rev()
            .fold(QM31::ZERO, |a, &c| a.mul(alpha[round]).add(c));
    value
}
    #[test]
    fn publication_semantic_defaults_match_pins() {
        use aspis_core::field::{M31,CM31,P};
        let mut state=0x3141_5926_5358_9793u64;
        for case in 0..256 {
            let mut limb=|| { state^=state<<13;state^=state>>7;state^=state<<17; M31(match case%4 {0=>0,1=>1,2=>P-1,_=>(state%u64::from(P))as u32}) };
            let mut element=|| QM31{c0:CM31{a:limb(),b:limb()},c1:CM31{a:limb(),b:limb()}};
            let polynomial=core::array::from_fn(|_|element());
            let alpha=core::array::from_fn(|_|element());
            assert_eq!(semantic_boundary(&polynomial),semantic_boundary_pinned(&polynomial));
            for round in 0..10 { assert_eq!(semantic_value(&polynomial,&alpha,round),semantic_value_pinned(&polynomial,&alpha,round)); }
        }
    }
}

#[cfg(all(test, not(feature = "lazy-boundary"), not(feature = "lazy-horner")))]
pub(crate) fn publication_compare_default_helpers<H: Digest32>(public:Public<'_>,bytes:&[u8],hash:H) {
    crate::r1_wire::publication_compare_default_decode(bytes);
    let verified=verify_unobserved(public,bytes,hash).unwrap();
    let prefix=Prefix::parse(bytes).unwrap();
    for round in 0..10 {
        let polynomial=prefix.validated_record(15+round as u8).unwrap().decode_k::<28>(0).unwrap();
        assert_eq!(semantic_boundary(&polynomial),publication_default_pins::semantic_boundary_pinned(&polynomial));
        assert_eq!(semantic_value(&polynomial,&verified.alpha,round),publication_default_pins::semantic_value_pinned(&polynomial,&verified.alpha,round));
    }
}

#[inline(never)]
fn horner_k(alpha: QM31, p: &[[u64;8];28]) -> [u64;8] {
    const P: u64 = 2147483647;
    let fold = |v:u64| (v & P) + (v >> 31);
    let red = |v:u64| { let v=fold(fold(v)); if v>=P {v-P} else {v} };
    let [x,y,z,w,_,_,_,_] = E::from_qm31(alpha).to_limbs().map(u64::from);
    let r = red(2*z + P - w);
    let t = red(z + 2*w);
    let mut a = p[27];
    // The two K components occupy slots (0,1,4,5) and (2,3,6,7).
    // Each sum is at most 4*P*(P-1)+(P-1), which fits in u64.
    for j in (0..27).rev() {
        a = [
            red(a[0]*x+a[1]*(P-y)+a[4]*r+a[5]*(P-t)+p[j][0]),
            red(a[0]*y+a[1]*x+a[4]*t+a[5]*r+p[j][1]),
            red(a[2]*x+a[3]*(P-y)+a[6]*r+a[7]*(P-t)+p[j][2]),
            red(a[2]*y+a[3]*x+a[6]*t+a[7]*r+p[j][3]),
            red(a[0]*z+a[1]*(P-w)+a[4]*x+a[5]*(P-y)+p[j][4]),
            red(a[0]*w+a[1]*z+a[4]*y+a[5]*x+p[j][5]),
            red(a[2]*z+a[3]*(P-w)+a[6]*x+a[7]*(P-y)+p[j][6]),
            red(a[2]*w+a[3]*z+a[6]*y+a[7]*x+p[j][7]),
        ];
    }
    a
}
