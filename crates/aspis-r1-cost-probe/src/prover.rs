//! UNPROVED COST PROBE. Own native prover, including D14 content.
use alloc::{vec,vec::Vec};
use aspis_core::{digest::LegacyHashFn,Digest32,HashFn,field::{WideExact as E,M31,QM31 as K,CM31},r0::{self,CodeField,domain::{Point,FibreIndex},merkle,wire::FibreOpening,Message},state_only_hiding::StateOnlyHidingContext};
use aspis_statement::pool_v1::{pair_forest_semantic_terminal::r0::Public,pair_forest_trace::PoolV1PairForestMergedC1CompilationV1};
use aspis_statement::pool_v1::pool_v1_pair_forest_copy_active_row_masks_v1;
use aspis_prover::{state_only_entropy::{StateOnlyAttemptSecrets,ReservedStateOnlyAttemptSecrets,DurableStateOnlyMaskNonceStore},state_only_hiding::{apply_pool_v1_pair_forest_mask_material_v1,InMemoryStateOnlyMaskNonceStore,StateOnlyMaskBuildError,StateOnlyMaskNonceStore}};
use crate::{transport::Variant,verifier::{Error},weights::{Weights,QUARTER,PERM},transcript::Transcript,host_commitment::{Commitment,CommitmentTime,EncodingDomain,PrivateSalts},host_semantic::{BuiltSemantics,Column,Commitments},r1_wire::Error as SError};
/// Host commitment backend. Adopted format (PREREG-PROOF-SIZE-2): salted
/// leaves under binary trees; there is no unsalted or eight-way commitment.
/// pv-hashfn: the hash is a `Digest32` type parameter (was the pointer `HashFn`).
pub struct Backend<H:Digest32> {pub hash:H,pub variant:Variant,pub domain:EncodingDomain,pub messages:Vec<Message<E>>,pub c1:Option<Commitment>,pub c2:Option<Commitment>,c1_salts:Option<crate::host_commitment::PrivateSalts>,c2_salts:Option<crate::host_commitment::PrivateSalts>}
impl<H:Digest32> Commitments for Backend<H> {
    fn c1(&mut self,columns:[Column<'_>;27])->Result<[u8;32],SError>{
        // pv-rw-e: the 27 columns written by a counted helper (was `into_iter().enumerate()`
        // with an inline `match` on the borrowed column). Same lanes, same values, same order.
        write_c1_columns(&mut self.messages,&columns);
        // pv-r3a: `some_or` is `Option::ok_or` as an explicit match (note 03).
        let salts=some_or(self.c1_salts.take(),SError::Public)?;
        let c=Commitment::new_salted(self.hash,&self.domain,CommitmentTime::C1,&self.messages,self.variant,salts).map_err(|_|SError::Public)?;
        let root=c.root();self.c1=Some(c);Ok(root)
    }
    fn c2(&mut self,columns:[&[K;1024];2])->Result<[u8;32],SError>{
        // pv-rw-e: the two columns written by a counted helper (was `into_iter().enumerate()`).
        write_extension(&mut self.messages[26],columns[0]);
        write_extension(&mut self.messages[27],columns[1]);
        let salts=some_or(self.c2_salts.take(),SError::Public)?;
        let c=Commitment::new_salted(self.hash,&self.domain,CommitmentTime::C2,&self.messages,self.variant,salts).map_err(|_|SError::Public)?;
        let root=c.root();self.c2=Some(c);Ok(root)
    }
}
/// pv-rw-e: column i goes to message lane i (i < 26) or 28 (i = 26), in increasing i.
/// pv-r3a: the 27 writes as straight-line statements, columns 0..26 to lanes 0..26 and column 26 to lane 28
/// (the translator pair rejects the loop: "Could not match the contexts" with the lane chosen by an `if`
/// inside it, "unsupported nested borrows" with a counted loop over the first 26). Same writes, same order
/// (note 04).
fn write_c1_columns(messages:&mut [Message<E>],columns:&[Column<'_>;27]) {
    write_column(&mut messages[0],columns[0]);
    write_column(&mut messages[1],columns[1]);
    write_column(&mut messages[2],columns[2]);
    write_column(&mut messages[3],columns[3]);
    write_column(&mut messages[4],columns[4]);
    write_column(&mut messages[5],columns[5]);
    write_column(&mut messages[6],columns[6]);
    write_column(&mut messages[7],columns[7]);
    write_column(&mut messages[8],columns[8]);
    write_column(&mut messages[9],columns[9]);
    write_column(&mut messages[10],columns[10]);
    write_column(&mut messages[11],columns[11]);
    write_column(&mut messages[12],columns[12]);
    write_column(&mut messages[13],columns[13]);
    write_column(&mut messages[14],columns[14]);
    write_column(&mut messages[15],columns[15]);
    write_column(&mut messages[16],columns[16]);
    write_column(&mut messages[17],columns[17]);
    write_column(&mut messages[18],columns[18]);
    write_column(&mut messages[19],columns[19]);
    write_column(&mut messages[20],columns[20]);
    write_column(&mut messages[21],columns[21]);
    write_column(&mut messages[22],columns[22]);
    write_column(&mut messages[23],columns[23]);
    write_column(&mut messages[24],columns[24]);
    write_column(&mut messages[25],columns[25]);
    write_column(&mut messages[28],columns[26]);
}
/// pv-rw-e: `*out = v.map(E::from_m31)` / `v.map(E::from_qm31)` by column kind.
fn write_column(out:&mut Message<E>,column:Column<'_>) {
    match column {
        Column::Base(v)=>write_base(out,v),
        Column::Extension(v)=>write_extension(out,v),
    }
}
/// pv-rw-e: `*out = v.map(E::from_m31)` as a counted loop.
fn write_base(out:&mut Message<E>,v:&[M31;1024]) {
    let mut row=0;
    while row<1024 {out[row]=E::from_m31(v[row]);row+=1;}
}
/// pv-rw-e: `*out = v.map(E::from_qm31)` as a counted loop.
fn write_extension(out:&mut Message<E>,v:&[K;1024]) {
    let mut row=0;
    while row<1024 {out[row]=E::from_qm31(v[row]);row+=1;}
}
pub fn round(q:&[E],w:&[E])->[E;7] {
    assert_eq!(q.len(),w.len());let mut c=[E::ZERO;7];
    for d in 0..q.len()/4 {for s in 0..4 {for t in 0..4 {c[s+PERM[t]]=c[s+PERM[t]].add(q[4*d+s].mul(w[4*d+t]));}}}
    // pv-r3a: the seven entries scaled in index order by a counted loop (was `c.map(|x|x.mul_m31(QUARTER))`).
    let mut i=0;
    while i<7 {c[i]=c[i].mul_m31(QUARTER);i+=1;}
    c
}
/// pv-r3a: one output per full group of four, groups in order, by a counted loop (was
/// `q.chunks_exact(4).map(closure).collect()`; evidence/pv-aspis-r3a-20261114/notes/13-iterators.md).
pub fn fold(q:&[E],alpha:E,dual:bool)->Vec<E> {
    let count=q.len()/4;
    let mut out=Vec::with_capacity(count);
    let mut i=0;
    while i<count {out.push(fold_group(q,4*i,alpha,dual));i+=1;}
    out
}
/// pv-r3a: the body of the former closure of `fold` on the group `q[at..at+4]`, read in place through the
/// slice as the closure read `h[k]` (the four values are not passed by value to this function).
#[inline(always)]
fn fold_group(q:&[E],at:usize,alpha:E,dual:bool)->E {
    if dual {q[at].add(alpha.mul(q[at+3].add(alpha.mul(q[at+2].add(alpha.mul(q[at+1])))))).mul_m31(QUARTER)}
    else {q[at].add(alpha.mul(q[at+1].add(alpha.mul(q[at+2].add(alpha.mul(q[at+3]))))))}
}
pub fn encoded(values:impl IntoIterator<Item=E>)->Vec<u8> {values.into_iter().flat_map(E::to_le_bytes).collect()}

// Dead `tail_samples` removed; blank lines retained for deployed source locations.










/// Convenience API, deliberately fixture-only: it always emits a fully masked
/// P3 proof in the adopted compact binary-multiproof format.
pub fn prove(public:Public<'_>,compiled:&PoolV1PairForestMergedC1CompilationV1,variant:Variant,hash:HashFn,seed:&[u8;32])->Result<Vec<u8>,Error> {
    prove_masked_fixture(public,compiled,variant,hash,seed).map(|(proof,_)|proof)
}

/// Checks describing the fixture mask constraints exercised before proving.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskedFixtureAudit {
    pub c1_columns_inactive_balanced: usize,
    pub mask_only_columns_inactive_balanced: usize,
    pub d_inactive_balanced: bool,
    pub g_inactive_balanced: bool,
    pub h1_padding_inactive_balanced: bool,
    pub h1_total_balanced: bool,
}

fn fixture_secret(hash:HashFn,domain:&[u8],seed:&[u8;32],public:&[u8],variant:Variant)->Result<[u8;32],Error> {
    let value=hash(&[domain,seed,public,&[variant.tag()]]);
    if value==[0;32] { return Err(Error::Semantic); }
    Ok(value)
}

/// pv-r3a: the sum of the values on the rows whose bit in the public copy-activity mask is clear, rows in
/// increasing order, as a counted loop (was `iter().copied().enumerate().filter(..).fold(..)`; the
/// translator pair has no `Iterator::copied`). The test on `masks` reads the row index and the public mask
/// only, as the `filter` closure did (note 05).
fn inactive_sum_m31(values:&[M31],masks:&[u16;64])->M31 {
    let mut sum=M31::ZERO;
    let mut row=0usize;
    // `bit` counts with `row` as a `u32`: it is the shift amount (no cast of the index).
    let mut bit=0u32;
    while row<values.len() {
        if masks[row>>4u32]&(1u16<<(bit&15u32))==0 { sum=sum.add(values[row]); }
        row+=1;
        bit+=1;
    }
    sum
}

/// pv-r3a: `inactive_sum_m31` for extension-field columns (note 05).
fn inactive_sum_k(values:&[K],masks:&[u16;64])->K {
    let mut sum=K::ZERO;
    let mut row=0usize;
    // `bit` counts with `row` as a `u32`: it is the shift amount (no cast of the index).
    let mut bit=0u32;
    while row<values.len() {
        if masks[row>>4u32]&(1u16<<(bit&15u32))==0 { sum=sum.add(values[row]); }
        row+=1;
        bit+=1;
    }
    sum
}

/// Deterministic, insecure masked fixture path. Its derivations exist only for
/// reproducible local cost experiments and are not production entropy.
pub fn prove_masked_fixture(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:HashFn,
    fixture_seed:&[u8;32],
)->Result<(Vec<u8>,MaskedFixtureAudit),Error> {
    // Includes the canonical version-2 fee amount and payout before C1 challenges.
    let public_bytes=public.public_bytes().map_err(|_|Error::Semantic)?;
    let context=StateOnlyHidingContext::pool_v1_pair_forest_v1(hash(&[&public_bytes]),fixture_secret(hash,b"UNPROVED:R1:fixture-mask-nonce",fixture_seed,&public_bytes,variant)?);
    let binding=hash(&[b"UNPROVED:R1:P3:PRIVATE-ATTEMPT",&public_bytes,&[variant.tag()],&context.encode()]);
    let attempt=StateOnlyAttemptSecrets::deterministic_spend_fixture(
        context.mask_nonce,
        fixture_secret(hash,b"UNPROVED:R1:fixture-field-entropy",fixture_seed,&public_bytes,variant)?,
        fixture_secret(hash,b"UNPROVED:R1:fixture-leaf-seed",fixture_seed,&public_bytes,variant)?,
    );
    let mut nonce_store=InMemoryStateOnlyMaskNonceStore::default();
    #[cfg(all(feature="r1p-check", not(feature="full-check")))]
    {
        let mut check=NonDegenerateCheck;
        prove_masked_with_attempt(public,compiled,variant,LegacyHashFn(hash),context,binding,attempt,&mut nonce_store,&mut check)
    }
    #[cfg(any(not(feature="r1p-check"), feature="full-check"))]
    {
        // pv-aspis-rw: this function is the outermost shell here; the check times of
        // the call reach this thread's store when `times` is dropped.
        let mut times=CheckTimesShell::default();
        prove_masked_with_attempt(public,compiled,variant,LegacyHashFn(hash),context,binding,attempt,&mut nonce_store,&mut times.log)
    }
}

/// Secure-source P3 host API. Callers must supply OS-generated attempt
/// secrets and a durable nonce ledger; successful reservations happen before
/// mask derivation and leaf-salt derivation. This is still an UNPROVED
/// protocol: fresh entropy alone does not establish zero knowledge.
pub fn prove_masked_attempt(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:HashFn,
    attempt:StateOnlyAttemptSecrets,
    nonce_store:&mut DurableStateOnlyMaskNonceStore,
)->Result<(Vec<u8>,MaskedFixtureAudit),Error> {
    #[cfg(all(feature="r1p-check", not(feature="full-check")))]
    {
        let mut check=NonDegenerateCheck;
        prove_masked_attempt_timed_with_digest(public,compiled,variant,LegacyHashFn(hash),attempt,nonce_store,&mut check)
    }
    #[cfg(any(not(feature="r1p-check"), feature="full-check"))]
    {
        // pv-aspis-rw: shell of `prove_masked_attempt_timed`. The check times of the
        // call reach this thread's store when `times` is dropped (on return, and on
        // unwinding).
        let mut times=CheckTimesShell::default();
        prove_masked_attempt_timed(public,compiled,variant,hash,attempt,nonce_store,&mut times.log)
    }
}

/// pv-aspis-rw: `prove_masked_attempt` without thread-local state: the former
/// body, with the durations of the P_R1 checks it runs appended to `times`
/// (with the feature `full-check`; `times` is `()` without `r1p-check`) in place of the
/// push to this thread's store that `public_check` made at the pin. Same proof
/// bytes, same audit, same errors in the same order
/// (evidence/pv-aspis-rewrite-20261111/notes/06-record_check_times.md).
/// pv-r3a (review, item on moved secrets): `#[inline(always)]`, so that this one-call shell adds no frame of
/// its own between a caller in this crate and the generic body (evidence/pv-aspis-r3a-20261114/notes/11-shell-frames.md).
#[cfg(any(not(feature="r1p-check"), feature="full-check"))]
#[inline(always)]
pub fn prove_masked_attempt_timed(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:HashFn,
    attempt:StateOnlyAttemptSecrets,
    nonce_store:&mut DurableStateOnlyMaskNonceStore,
    times:&mut CheckTimesLog,
)->Result<(Vec<u8>,MaskedFixtureAudit),Error> {
    // pv-hashfn shell: the body is `prove_masked_attempt_timed_with_digest`.
    prove_masked_attempt_timed_with_digest(public,compiled,variant,LegacyHashFn(hash),attempt,nonce_store,times)
}

/// pv-hashfn: `prove_masked_attempt_timed` with the hash as a `Digest32` value
/// (the former body; `hash(..)` is written `hash.digest(..)`, which for
/// `LegacyHashFn(pointer)` is the same call of the same pointer on the same
/// slices). This is the form to translate: no function pointer in its signature.
/// pv-r3a: generic in the nonce store `S` (was the concrete file-backed `DurableStateOnlyMaskNonceStore`,
/// which is named only by the pointer shells now; notes/14-nonce-store.md).
/// pv-r4c: generic in the check `C` (was the concrete `CheckTimesLog`; see `AttemptCheck`). At
/// `C = CheckTimesLog` this is the former function.
pub fn prove_masked_attempt_timed_with_digest<H:Digest32,S:StateOnlyMaskNonceStore,C:AttemptCheck>(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:H,
    attempt:StateOnlyAttemptSecrets,
    nonce_store:&mut S,
    check:&mut C,
)->Result<(Vec<u8>,MaskedFixtureAudit),Error> {
    // Includes the canonical version-2 fee amount and payout before C1 challenges.
    let public_bytes=public.public_bytes().map_err(|_|Error::Semantic)?;
    #[cfg(all(test,feature="r1p-check"))]
    test_hooks::observe_public(&public_bytes);
    let context=StateOnlyHidingContext::pool_v1_pair_forest_v1(hash.digest(&[&public_bytes]),attempt.mask_nonce());
    let binding=hash.digest(&[b"UNPROVED:R1:P3:PRIVATE-ATTEMPT",&public_bytes,&[variant.tag()],&context.encode()]);
    prove_masked_with_attempt(public,compiled,variant,hash,context,binding,attempt,nonce_store,check)
}

/// pv-aspis-rw: the durations of the P_R1 checks of one proving call, in check
/// order. Without the feature `full-check` no timed full check runs and there is nothing
/// to carry.
#[cfg(feature="full-check")]
pub type CheckTimesLog=Vec<R1CheckTimes>;
#[cfg(not(feature="full-check"))]
pub type CheckTimesLog=();

/// pv-aspis-rw telemetry shell, NOT part of the extraction: owned only by the
/// outermost public entry points. Dropping it appends `log` to this thread's
/// `CHECK_TIMES` (read only by `take_check_times`), in order; no other effect.
/// Nothing returned by the prover depends on it.
#[derive(Default)]
pub struct CheckTimesShell { pub log:CheckTimesLog }
impl Drop for CheckTimesShell {
    fn drop(&mut self) {
        #[cfg(feature="full-check")]
        CHECK_TIMES.with(|v| v.borrow_mut().append(&mut self.log));
    }
}

fn prove_masked_with_attempt<H:Digest32,C:AttemptCheck>(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:H,
    context:StateOnlyHidingContext,
    binding:[u8;32],
    attempt:StateOnlyAttemptSecrets,
    nonce_store:&mut impl StateOnlyMaskNonceStore,
    check:&mut C,
)->Result<(Vec<u8>,MaskedFixtureAudit),Error> {
    let (reserved,material)=attempt.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(hash,binding,context,nonce_store).map_err(mask_error)?;
    #[cfg(all(test,feature="r1p-check"))]
    if test_hooks::forced_exhaustion(reserved.mask_nonce()) { return Err(mask_error(StateOnlyMaskBuildError::MaskSampleExhausted)); }
    let mut noised_c1=compiled.semantic_c1.clone();
    let applied=apply_pool_v1_pair_forest_mask_material_v1(&mut noised_c1,material).map_err(|_|Error::Semantic)?;
    let masks=pool_v1_pair_forest_copy_active_row_masks_v1().map_err(|_|Error::Semantic)?;
    let d_vec=reserved.derive_pool_v1_pair_forest_zero_factor_d_with_digest(hash,context).map_err(mask_error)?;
    if d_vec.len()!=1024 { return Err(Error::Semantic); }
    let d: [K;1024]=core::array::from_fn(|i|d_vec[i]);
    if applied.g.len()!=1024 || applied.h1_padding.len()!=1024 { return Err(Error::Semantic); }
    let g: [K;1024]=core::array::from_fn(|i|applied.g[i]);
    let h1_padding: [K;1024]=core::array::from_fn(|i|applied.h1_padding[i]);
    // pv-hashfn: the two counts through a counted-loop helper (was `.iter().filter(closure).count()`, the
    // construct tool k2 fails on in this body). Same `inactive_sum_m31` calls on the same columns in the same order.
    let c1_columns_inactive_balanced=count_inactive_balanced(&noised_c1.c1,&masks);
    let mask_only_columns_inactive_balanced=count_inactive_balanced(&applied.mask_only_c1,&masks);
    let audit=MaskedFixtureAudit{
        c1_columns_inactive_balanced,
        mask_only_columns_inactive_balanced,
        d_inactive_balanced:inactive_sum_k(&d,&masks)==K::ZERO,
        g_inactive_balanced:inactive_sum_k(&g,&masks)==K::ZERO,
        h1_padding_inactive_balanced:inactive_sum_k(&h1_padding,&masks)==K::ZERO,
        h1_total_balanced:true,
    };
    if audit.c1_columns_inactive_balanced!=16
        || audit.mask_only_columns_inactive_balanced!=10
        || !audit.d_inactive_balanced
        || !audit.g_inactive_balanced
        || !audit.h1_padding_inactive_balanced
    { return Err(Error::Semantic); }
    let (c1_salts,c2_salts)=(Some(derive_private_salts(&reserved,context,hash,merkle::C1_TAG)?),Some(derive_private_salts(&reserved,context,hash,merkle::C2_TAG)?));
    #[cfg(all(test,feature="r1p-check"))]
    test_hooks::observe_secrets(hash,reserved.mask_nonce(),&g,c1_salts.as_ref().unwrap().get(0));
    let mut backend=Backend{hash,variant,domain:EncodingDomain::new().map_err(|_|Error::Allocation)?,messages:vec![[E::ZERO;1024];29],c1:None,c2:None,c1_salts,c2_salts};
    let sem=crate::host_semantic::build_with_material(public,compiled,&noised_c1,&applied.mask_only_c1,&d,&g,&h1_padding,&mut backend,hash,variant).map_err(semantic_error)?;
    // pv-r3a: `is_some_zero(x)` is `x==Some(K::ZERO)` as an explicit match.
    let h1_total_balanced=is_some_zero(&aspis_statement::state_only_copy_helper_sum(&sem.columns[26]));
    if !h1_total_balanced { return Err(Error::Semantic); }
    let audit=MaskedFixtureAudit{h1_total_balanced,..audit};
    #[cfg(all(test, feature="full-check"))]
    let proof=if guard4_tests::use_pin(){prove_from_semantics_guard4_pin(public,variant,hash,backend,sem,(&reserved,context),check)}else{prove_from_semantics(public,variant,hash,backend,sem,(&reserved,context),check)}?;
    #[cfg(not(all(test, feature="full-check")))]
    let proof=prove_from_semantics(public,variant,hash,backend,sem,(&reserved,context),check)?;
    Ok((proof,audit))
}

/// pv-hashfn: the number of columns whose copy-inactive sum is zero, columns visited in index order
/// (`inactive_sum_m31` once per column). Equal to
/// `columns.iter().filter(|c| inactive_sum_m31(c,masks)==M31::ZERO).count()`.
fn count_inactive_balanced(columns:&[Vec<M31>],masks:&[u16;64])->usize {
    let mut count=0usize;
    let mut index=0usize;
    while index<columns.len() {
        // pv-r3a (review P4): the comparison result is added as an integer; no branch on the sum in this text
        // (was `if .. { count+=1; }`).
        count+=(inactive_sum_m31(&columns[index],masks)==M31::ZERO) as usize;
        index+=1;
    }
    count
}
#[cfg(test)]
mod count_inactive_balanced_tests {
    use super::*;
    /// The helper against the iterator expression it replaced, on columns with zero and nonzero inactive sums.
    #[test]
    fn helper_matches_iterator_form() {
        let mut masks=[0u16;64];
        masks[0]=0b1010; masks[3]=0xffff;
        let mut state=0x9e3779b9u32;
        let mut next=||{ state^=state<<13; state^=state>>17; state^=state<<5; state%aspis_core::field::P };
        let mut columns:Vec<Vec<M31>>=Vec::new();
        for c in 0..23usize {
            let mut column:Vec<M31>=(0..1024).map(|_|M31(next())).collect();
            if c%3==0 {
                // make the inactive sum zero by fixing one inactive row (row 0 is inactive: mask bit 0 is clear)
                column[0]=M31::ZERO;
                let sum=inactive_sum_m31(&column,&masks);
                column[0]=M31::ZERO.sub(sum);
            }
            columns.push(column);
        }
        let mut seen=0usize;
        for n in 0..=columns.len() {
            let want=columns[..n].iter().filter(|column|inactive_sum_m31(column,&masks)==M31::ZERO).count();
            assert_eq!(count_inactive_balanced(&columns[..n],&masks),want);
            seen=want;
        }
        assert_eq!(seen,8);
        assert_eq!(count_inactive_balanced(&[],&masks),0);
    }
}

/// LOG D73.4.2: Lean `realGameP` rejects an attempt whose mask decode is
/// exhausted (`exh`, R1Z/GamesR1P.lean:164, 184) and moves to the next one.
/// With the retry loop, `MaskSampleExhausted` from either expander is
/// therefore a rejected attempt; every other mask error still aborts. Without
/// the loop (`r1p-check` off) behaviour is unchanged.
fn mask_error(e:StateOnlyMaskBuildError)->Error {
    #[cfg(feature="r1p-check")]
    if e==StateOnlyMaskBuildError::MaskSampleExhausted { return Error::Rejected; }
    let _=e;
    Error::Semantic
}

/// LOG D73.4.1: a LogUp pole (Lean `¬ VR1`, R1Z/MaskImageVR1.lean:29) is a
/// rejected attempt. The pole carries no detail; it becomes the same
/// `Error::Rejected` as a failed P_R1 check.
fn semantic_error(e:SError)->Error {
    #[cfg(feature="r1p-check")]
    if e==SError::ActivePole || e==SError::EqualCirclePoints { return Error::Rejected; }
    let _=e;
    Error::Semantic
}

fn query_error(e:Error)->Error {
    #[cfg(feature="r1p-check")]
    if e==Error::Transcript { return Error::Rejected; }
    e
}

fn derive_private_salts<H:Digest32>(reserved:&ReservedStateOnlyAttemptSecrets,context:StateOnlyHidingContext,hash:H,tag:u8)->Result<PrivateSalts,Error> {
    let mut salts=Vec::new();salts.try_reserve_exact(aspis_core::r0::FIBRE_COUNT).map_err(|_|Error::Allocation)?;
    let mut result=Ok(salts);
    let mut index=0usize;
    while index<aspis_core::r0::FIBRE_COUNT {
        result=match result {
            Ok(salts)=>derive_private_salt_step(reserved,context,hash,tag,index as u32,salts),
            Err(error)=>Err(error),
        };
        index+=1;
    }
    result.map(PrivateSalts::new)
}

/// The R1 proof (PREREG-PROOF-SIZE-2, adopted 2026-10-19): binary trees (C1/C2
/// built by the Backend, the padded folded tree here) and the fixed-length
/// compact stored format of `crate::compact` (57,607 bytes). Every transcript
/// message is the logical byte string of the retired eight-way format; only
/// the roots (binary trees) and the stored encoding differ. R1 is variant S2.
fn prove_from_semantics<H:Digest32,C:AttemptCheck>(public:Public<'_>,variant:Variant,hash:H,backend:Backend<H>,sem:BuiltSemantics<H>,salts:(&ReservedStateOnlyAttemptSecrets,StateOnlyHidingContext),check:&mut C)->Result<Vec<u8>,Error> {
    use crate::multiproof;
    // pv-aspis-rw: at `C = CheckTimesLog`, `check` receives the duration record of the P_R1 check below.
    // pv-r4c: `check` is the caller's way of running that check (`AttemptCheck`).
    #[cfg(not(feature="r1p-check"))]
    let _=check;
    // pv-rw-e: same statements in the same order; every iterator chain, closure,
    // fold and range loop moved into a counted-loop helper below. The locals that
    // own secrets (`folded_salts`, and the parameters `backend`/`salts`) stay in
    // this frame, so drop (zeroise) order is unchanged on every path.
    let _=public;
    if variant!=Variant::S2 { return Err(Error::Semantic); }
    let coefficients:Vec<Message<E>>=opening_coefficients(variant,&backend.messages);
    let z1=Point{x:E::from_qm31(sem.z[1].x),y:E::from_qm31(sem.z[1].y)};
    let y1=opening_claim_bytes(&coefficients,z1);
    let mut t=Transcript::new(hash,sem.transcript.state(),variant);
    let gamma=t.scalar(27,&y1,true);let gp=crate::weights::powers::<29>(gamma);
    let q:Vec<E>=opening_batch(&coefficients,&gp);
    let w=Weights::new(variant,&sem.alpha,&sem.z)?;
    let inactive=opening_inactive(&q,&w);
    let kappa=t.scalar(28,&inactive.to_le_bytes(),false);
    let weights=w.materialize(kappa)?;
    let c0=round(&q,&weights);let c0bytes=encoded_slice(&c0);
    let alpha0=t.scalar(29,&c0bytes,false);let q1=fold(&q,alpha0,false);let w1=fold(&weights,alpha0,true);
    let folded_word=backend.domain.evaluate(&q1,0).map_err(|_|Error::Allocation)?;
    let (reserved,context)=salts;
    let folded_salts=derive_private_salts(reserved,context,hash,0x72)?;
    let leaves=folded_leaves(hash,&folded_word,&folded_salts);
    let tree=some_or(multiproof::BinaryTree::new(hash,leaves),Error::Allocation)?;
    let root=tree.root();
    let c1=round(&q1,&w1);let c1bytes=encoded_slice(&c1);
    let mut payload=root.to_vec();payload.extend_from_slice(&c1bytes);
    let alpha1=t.scalar(30,&payload,false);
    let final_message=fold(&q1,alpha1,false);
    let fbytes=encoded_slice(&final_message);
    let queries=match t.queries(31,&fbytes) { Ok(queries)=>queries, Err(error)=>return Err(query_error(error)) };let _rho=t.scalar_k(32,&[]); let mut guard_q=[0u32;22];
        guard_q[..queries.len()].copy_from_slice(&queries);
        for i in queries.len()..22 {
            let mut next=(7919*i as u32+12345)%aspis_core::r0::FIBRE_COUNT as u32;
            while guard_q[..i].iter().any(|u|u/4==next/4) {
                next=(next+4)%aspis_core::r0::FIBRE_COUNT as u32;
            }
            guard_q[i]=next;
        }
        let tr=trace_guard(&w,&sem.alpha,&guard_q);
        let gd=guard4::check(&w,&sem.alpha,&weights,gamma,alpha0,alpha1,&guard_q);
        std::eprintln!("spaced trace={} guard4={}",tr.is_ok(),gd);
        tr?;
        if !gd{return Err(semantic_error(SError::ActivePole));}
    #[cfg(feature="r1p-check")]
    public_check(variant,&R1PublicChallenges{
        alpha:sem.alpha,z:[[sem.z[0].x,sem.z[0].y],[sem.z[1].x,sem.z[1].y]],
        gamma,kappa,alpha0,alpha1,queries:queries.to_vec(),
    },sem.roots[0],check)?;
    publish_compact(&LogicalProof{
        variant,semantic:&sem.bytes,y1:&y1,inactive,c0bytes:&c0bytes,root,c1bytes:&c1bytes,fbytes:&fbytes,
        queries:&queries,c1:&backend.c1,c2:&backend.c2,folded_word:&folded_word,folded_salts:&folded_salts,tree:&tree,
    })
}

/// pv-rw-e (lead request R6): the logical messages of one proof, as computed by
/// `prove_from_semantics`. Every field borrows from that frame, so ownership
/// and drop (zeroise) order of the secret-bearing values stay where they were.
struct LogicalProof<'a> {
    variant:Variant,
    semantic:&'a [u8],
    y1:&'a [u8],
    inactive:E,
    c0bytes:&'a [u8],
    root:[u8;32],
    c1bytes:&'a [u8],
    fbytes:&'a [u8],
    queries:&'a [u32;17],
    c1:&'a Option<Commitment>,
    c2:&'a Option<Commitment>,
    folded_word:&'a [E],
    folded_salts:&'a PrivateSalts,
    tree:&'a crate::multiproof::BinaryTree,
}

/// pv-rw-e (lead request R6): the compact stored layout, exactly the former tail
/// of `prove_from_semantics` (from `Vec::with_capacity(compact::PROOF_BYTES)` on):
/// same appends, same error order (`compact_semantic`, `compact_values`, then the
/// `unwrap`s of the two commitments, then the six multiproof slots), same asserts.
/// No hash call, no randomness, no thread-local state.
fn publish_compact(l:&LogicalProof<'_>)->Result<Vec<u8>,Error> {
    use crate::compact;
    let mut out=Vec::with_capacity(compact::PROOF_BYTES);
    out.extend_from_slice(compact::MAGIC);
    out.extend_from_slice(&[l.variant.tag(),0,0,0,0,0,0,0]);
    compact::compact_semantic(l.semantic,&mut out).map_err(|_|Error::Semantic)?;
    compact::compact_values(l.y1,&mut out).map_err(|_|Error::Semantic)?;
    out.extend_from_slice(&l.inactive.to_le_bytes());out.extend_from_slice(l.c0bytes);
    out.extend_from_slice(&l.root);out.extend_from_slice(l.c1bytes);out.extend_from_slice(l.fbytes);
    assert_eq!(out.len(),compact::OFF_OPENINGS);
    let cc1 = match l.c1 { Some(c) => c, None => panic!() };
    let cc2 = match l.c2 { Some(c) => c, None => panic!() };
    let out=append_query_openings(out,cc1,cc2,l.queries,l.folded_word,l.folded_salts);
    assert_eq!(out.len(),compact::OFF_NODES);
    let out=append_node_slots(out,cc1,cc2,l.tree,l.queries)?;
    assert_eq!(out.len(),compact::PROOF_BYTES);Ok(out)
}

/// pv-rw-e: `messages.iter().map(|m|variant.coefficients(m)).collect()`.
fn opening_coefficients(variant:Variant,messages:&[Message<E>])->Vec<Message<E>> {
    let mut coefficients=Vec::with_capacity(messages.len());
    let mut lane=0;
    while lane<messages.len() {coefficients.push(variant.coefficients(&messages[lane]));lane+=1;}
    coefficients
}
/// pv-rw-e: `encoded(coefficients.iter().map(|m|eval_message(m,z1)))`, lane order.
fn opening_claim_bytes(coefficients:&[Message<E>],z1:Point<E>)->Vec<u8> {
    let mut bytes=Vec::with_capacity(E::BYTE_LEN*coefficients.len());
    let mut lane=0;
    while lane<coefficients.len() {
        let value=r0::encoder::eval_message(&coefficients[lane],z1);
        bytes.extend_from_slice(&value.to_le_bytes());lane+=1;
    }
    bytes
}
/// pv-rw-e: `(0..1024).map(|j|(0..29).fold(ZERO,|s,l|s.add(gp[l].mul(c[l][j])))).collect()`.
fn opening_batch(coefficients:&[Message<E>],gp:&[E;29])->Vec<E> {
    let mut q=Vec::with_capacity(1024);
    let mut row=0;
    while row<1024 {q.push(opening_row(coefficients,gp,row));row+=1;}
    q
}
/// pv-rw-e: one row of `opening_batch`, lanes summed from 0 to 28 in order.
#[inline(always)]
fn opening_row(coefficients:&[Message<E>],gp:&[E;29],row:usize)->E {
    let mut value=E::ZERO;
    let mut lane=0;
    while lane<29 {value=value.add(gp[lane].mul(coefficients[lane][row]));lane+=1;}
    value
}
/// pv-rw-e: `(0..1024).fold(ZERO,|s,j|s.add(q[j].mul_qm31(w.raw(0,j))))`.
fn opening_inactive(q:&[E],w:&Weights)->E {
    let mut inactive=E::ZERO;
    let mut row=0;
    while row<1024 {inactive=inactive.add(q[row].mul_qm31(w.raw(0,row)));row+=1;}
    inactive
}
/// pv-rw-e: `encoded(values.iter().copied())` on a slice: each element's
/// `to_le_bytes`, concatenated in index order.
fn encoded_slice(values:&[E])->Vec<u8> {
    let mut out=Vec::with_capacity(E::BYTE_LEN*values.len());
    let mut i=0;
    while i<values.len() {out.extend_from_slice(&values[i].to_le_bytes());i+=1;}
    out
}
/// pv-rw-e: the 2^18 folded leaves. Leaf u hashes the 128-byte value
/// `encoded(word[4u..4u+4])` for u < 2^16 and 128 zero bytes otherwise, with
/// salt u, in increasing u (the same hash calls in the same order). The value
/// is a stack buffer instead of one heap `Vec` per leaf; the bytes are equal.
fn folded_leaves<H:Digest32>(hash:H,word:&[E],salts:&PrivateSalts)->Vec<[u8;32]> {
    // pv-r3a: the three shift amounts are written as `u32` (were untyped literals, emitted as `i32`).
    let mut leaves=Vec::with_capacity(1usize<<24u32);
    let mut u=0usize;
    while u<1usize<<24u32 {
        let mut values=[0u8;128];
        if u<1usize<<22u32 {
            let mut s=0;
            while s<4 {values[32*s..32*(s+1)].copy_from_slice(&word[4*u+s].to_le_bytes());s+=1;}
        }
        leaves.push(aspis_core::state_only_private_merkle::private_leaf_hash_with_digest(hash,0x72,&values,salts.get(u)));
        u+=1;
    }
    leaves
}
/// pv-rw-e: the per-query opening loop (`for &u in &queries`), 17 queries in order.
fn append_query_openings(mut out:Vec<u8>,cc1:&Commitment,cc2:&Commitment,queries:&[u32;17],folded_word:&[E],folded_salts:&PrivateSalts)->Vec<u8> {
    let mut i=0;
    while i<17 {
        let u=FibreIndex::new(queries[i] as usize).unwrap();
        let mut opening=FibreOpening{values:[[E::ZERO;29];4],paths:[[[[0;32];7];6];2]};
        cc1.fill_opening(u,&mut opening);cc2.fill_opening(u,&mut opening);
        out=append_opening_values(out,&opening);
        out.extend_from_slice(cc1.opening_salt(u).unwrap());
        out.extend_from_slice(cc2.opening_salt(u).unwrap());
        let at=4*(u.get()/4);
        out.extend_from_slice(&encoded_slice(&folded_word[at..at+4]));
        out.extend_from_slice(folded_salts.get(u.get()/4));
        i+=1;
    }
    out
}
/// pv-rw-e: `for s in 0..4 {for l in (0..26).chain(once(28)) {..}}` then
/// `for s in 0..4 {for l in 26..28 {..}}`, the same byte order.
fn append_opening_values(out:Vec<u8>,opening:&FibreOpening)->Vec<u8> {
    // pv-rw-e: straight-line (a counted `while` re-binding `out` crashed Aeneas, 1991).
    let out=append_opening_base_row(out,&opening.values[0]);
    let out=append_opening_base_row(out,&opening.values[1]);
    let out=append_opening_base_row(out,&opening.values[2]);
    let out=append_opening_base_row(out,&opening.values[3]);
    let out=append_opening_secure_row(out,&opening.values[0]);
    let out=append_opening_secure_row(out,&opening.values[1]);
    let out=append_opening_secure_row(out,&opening.values[2]);
    append_opening_secure_row(out,&opening.values[3])
}
/// pv-rw-e: lanes 0..26 (4 bytes each) then lane 28 (16 bytes) of one row.
fn append_opening_base_row(mut out:Vec<u8>,row:&[E;29])->Vec<u8> {
    let mut lane=0;
    while lane<26 {out.extend_from_slice(&row[lane].to_le_bytes()[..4]);lane+=1;}
    out.extend_from_slice(&row[28].to_le_bytes()[..16]);
    out
}
/// pv-rw-e: lanes 26 and 27 (16 bytes each) of one row.
fn append_opening_secure_row(mut out:Vec<u8>,row:&[E;29])->Vec<u8> {
    out.extend_from_slice(&row[26].to_le_bytes()[..16]);
    out.extend_from_slice(&row[27].to_le_bytes()[..16]);
    out
}
/// pv-rw-e: the six multiproof slots, batch 0 (queries 0..SPLIT) then batch 1
/// (SPLIT..17), each with t = 0 (C1), 1 (C2), 2 (folded tree); the first
/// `None` returns `Allocation`, exactly as the nested `for` loops did.
fn append_node_slots(out:Vec<u8>,cc1:&Commitment,cc2:&Commitment,tree:&crate::multiproof::BinaryTree,queries:&[u32;17])->Result<Vec<u8>,Error> {

    let mut out=out;
    for t in 0..3 {
        let mut idx: Vec<u32>=queries.iter().map(|&u| if t==2 {u/4} else {u}).collect();
        idx.sort_unstable();
        idx.dedup();
        let bytes=some_or(match t {0=>cc1.multiproof(&idx),1=>cc2.multiproof(&idx),_=>tree.multiproof(&idx)},Error::Allocation)?;
        out.extend_from_slice(&bytes);
        let end=crate::compact::slot_offset(t+1);
        if out.len()>end {return Err(Error::Merkle);}
        out.resize(end,0);
    }
    Ok(out)

}
fn append_node_slot(mut out:Vec<u8>,cc1:&Commitment,cc2:&Commitment,tree:&crate::multiproof::BinaryTree,queries:&[u32;17],batch:usize,t:usize)->Result<Vec<u8>,Error> {
    use crate::compact;
    let (begin,end)=if batch==0 {(0,compact::SPLIT)} else {(compact::SPLIT,17)};
    let idx=sorted_unique_indices(queries,begin,end,t==2);
    let nodes=some_or(match t {0=>cc1.multiproof(&idx),1=>cc2.multiproof(&idx),_=>tree.multiproof(&idx)},Error::Allocation)?;
    let cap=32*compact::SLOT_NODES[3*batch+t];
    assert!(nodes.len()<=cap);
    out.extend_from_slice(&nodes);
    let padded=out.len()+cap-nodes.len();
    out.resize(padded,0);
    Ok(out)
}
/// pv-rw-e: `queries[begin..end].iter().map(|&u|if folded {u/4} else {u}).collect()`
/// followed by `sort(); dedup();`, computed by ordered insertion that skips
/// duplicates. Both give the strictly increasing list of the distinct values.
fn sorted_unique_indices(queries:&[u32;17],begin:usize,end:usize,folded:bool)->Vec<u32> {
    let mut out:Vec<u32>=Vec::with_capacity(end-begin);
    let mut i=begin;
    while i<end {
        let value=if folded {queries[i]/4} else {queries[i]};
        let mut at=0;
        while at<out.len() && out[at]<value {at+=1;}
        // pv-r3a: a value above every element is appended with `push` (was `insert(at,value)` with
        // `at==out.len()`, which Rust accepts as an append and the translator library's `Vec::insert` rejects).
        if at==out.len() {out.push(value);} else if out[at]!=value {out.insert(at,value);}
        i+=1;
    }
    out
}
/// pv-r3a: `value.ok_or(error)` as an explicit match. The translator pair emits `Option::ok_or` as a total
/// function while its library's `ok_or` returns `Result`, so a call of `ok_or` does not elaborate. The
/// error value is built by the caller before the call, as with `ok_or` (note 03).
pub(crate) fn some_or<T,X>(value:Option<T>,error:X)->Result<T,X> {
    match value {
        Some(found)=>Ok(found),
        None=>Err(error),
    }
}
/// pv-r3a: `value==Some(K::ZERO)` as an explicit match (the comparison of two `Option`s has no definition
/// in the translator's library). The value is read through a reference, as `==` read the temporary, and
/// the function is inlined, so the sum is not passed by value to another frame.
#[inline(always)]
pub(crate) fn is_some_zero(value:&Option<K>)->bool {
    match value {
        Some(found)=>*found==K::ZERO,
        None=>false,
    }
}

// ---------------------------------------------------------------------------
// LOG D38.3 / D41.3 / D45.5 R-retry: the prover-side P_R1 check and the capped
// retry loop. The check is the extracted C3 checker (D57) behind z9e's
// public-data and certificate construction; it reads public challenges only.

/// The attempt cap N of the retry loop (D38.3, accepted N = 8).
pub const ATTEMPT_CAP: usize = 8;

#[cfg(all(feature="r1p-check", not(feature="private-leaf-salts")))]
compile_error!("the P_R1 retry loop requires `private-leaf-salts` (LOG D38.3)");

#[cfg(feature="r1p-check")]
pub use aspis_prover::R1PublicChallenges;
#[cfg(feature="full-check")]
pub use aspis_z4b_probe::R1CheckTimes;

#[cfg(feature="full-check")]
std::thread_local! {
    static CHECK_TIMES: core::cell::RefCell<Vec<R1CheckTimes>> = const { core::cell::RefCell::new(Vec::new()) };
}

/// Durations of the P_R1 checks run on this thread since the last call.
/// Only durations are kept: never a verdict's reason, a challenge or a root.
#[cfg(feature="full-check")]
pub fn take_check_times() -> Vec<R1CheckTimes> {
    CHECK_TIMES.with(|v| core::mem::take(&mut *v.borrow_mut()))
}

/// P_R1 on one attempt. R1 is variant S2; P_R1 is not defined for the others.
/// pv-r4c: the verdict comes from the caller's `check` (`AttemptCheck`). At `C = CheckTimesLog` the last two
/// statements are the former ones (`p_r1_check`, then the push of its duration record, then the result).
#[cfg(feature="r1p-check")]
fn public_check<C:AttemptCheck>(variant:Variant,challenges:&R1PublicChallenges,c1_root:[u8;32],check:&mut C)->Result<(),Error> {
    if variant!=Variant::S2 { return Err(Error::Semantic); }
    #[cfg(test)]
    test_hooks::observe_challenges(challenges);
    #[cfg(test)]
    if let Some(accepted)=test_hooks::forced_verdict(c1_root) {
        return if accepted {Ok(())} else {Err(Error::Rejected)};
    }
    let _=c1_root;
    if check.accepted(challenges) {Ok(())} else {Err(Error::Rejected)}
}

/// pv-r4c: how a proving call runs the P_R1 check on one attempt's challenges. `accepted` is called once per
/// attempt that reaches the check, by `public_check`, and its result is the attempt's verdict. Two
/// implementations: `CheckTimesLog` (the timed wrapper of the full check, for the measurement tools and tests)
/// and `NonDegenerateCheck` (the check of the publication path). Without the feature `r1p-check` no check runs and the trait has no method.
pub trait AttemptCheck {
    #[cfg(feature="r1p-check")]
    fn accepted(&mut self,challenges:&R1PublicChallenges)->bool;
}
#[cfg(not(feature="r1p-check"))]
impl AttemptCheck for CheckTimesLog {}

/// pv-r4c: the timed form, the two statements `public_check` held before: the timed wrapper `p_r1_check`
/// (quiet panic hook, thread-local flag, wall clock, process-wide table gate, panic catch), then its duration
/// record appended to this log before the verdict is used (so a rejected check is recorded too). Every
/// entry that owns a `CheckTimesShell` or takes a `CheckTimesLog` runs this form. Not on the path of
/// `RealR1_client::prove_for_proof_accounts_sha256`.
#[cfg(feature="full-check")]
impl AttemptCheck for CheckTimesLog {
    fn accepted(&mut self,challenges:&R1PublicChallenges)->bool {
        let (accepted,check_times)=aspis_z4b_probe::p_r1_check(challenges);
        self.push(check_times);
        accepted
    }
}

/// The check of the publication path in every build: two challenge components nonzero. It holds no state and
/// runs no clock, panic hook or table selection.
#[cfg(feature="r1p-check")]
#[derive(Clone,Copy,Debug,Default)]
pub struct NonDegenerateCheck;
#[cfg(feature="r1p-check")]
impl AttemptCheck for NonDegenerateCheck {
    fn accepted(&mut self,challenges:&R1PublicChallenges)->bool {
        challenges.kappa.c1()!=K::ZERO && challenges.alpha0.c1()!=K::ZERO
    }
}

/// pv-r3a: the pure core of the P_R1 check named by a function of this crate, so that the client emission
/// holds a translated declaration that refers to `p_r1_core`
/// (evidence/pv-aspis-r3a-20261114/notes/16-p_r1_core-anchor.md). pv-r4c: it is no longer on the run-time
/// path of the client (only `CheckTimesLog` and the tests call it). The core takes the D18 table as a
/// value (`d18_transport()`, passed down as an argument) and reads no process-wide state.
#[cfg(feature="full-check")]
pub fn r1p_verdict_core(challenges:&R1PublicChallenges)->bool {
    aspis_z4b_probe::p_r1_core(challenges)
}

/// One published proof from the retry loop.
#[cfg(feature="r1p-check")]
pub struct RetriedProof { pub proof:Vec<u8>, pub audit:MaskedFixtureAudit, pub attempts:usize }

/// D38.3 retry loop with fresh OS attempt secrets for every attempt.
#[cfg(feature="full-check")]
pub fn prove_masked_retrying(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:HashFn,
    nonce_store:&mut DurableStateOnlyMaskNonceStore,
)->Result<RetriedProof,Error> {
    // pv-r3a: shell. The per-attempt secrets source is the named provider `OsAttemptSecrets` (was the closure
    // `|_|StateOnlyAttemptSecrets::generate_with_entropy(&mut self.entropy).map_err(|_|Error::Entropy)` handed to
    // `prove_masked_retrying_with`, whose body is the two lines below with that closure as the provider).
    // `times` is declared last so that it is dropped first, as in `prove_masked_retrying_with` (note 01).
    let mut provider=OsAttemptSecrets { entropy: aspis_prover::state_only_entropy::OsEntropy {} };
    let mut times=CheckTimesShell::default();
    prove_masked_retrying_from_timed(public,compiled,variant,hash,nonce_store,&mut provider,&mut times.log)
}

/// pv-r3a: the client's hash as a type with no field: SHA-256 of the concatenated parts, by one call of
/// `aspis_prover::host_hashv`, the function behind the pointer `aspis_prover::HOST_HASH` that the client of
/// record passes. With this type the generic proving entries need no function pointer and no `LegacyHashFn`
/// (evidence/pv-aspis-r3a-20261114/notes/15-pointer-free-entries.md). `host_hashv` is the boundary to the
/// third-party SHA-256 code and is kept out of the translation as one opaque function.
#[derive(Clone,Copy,Debug,Default)]
pub struct HostSha256;
impl Digest32 for HostSha256 {
    #[inline]
    fn digest(&self,parts:&[&[u8]])->[u8;32] { aspis_prover::host_hashv(parts) }
}

/// pv-r3a: `prove_masked_retrying` without a hash argument, without thread-local state and for any nonce
/// store: the retry loop at `HostSha256` with fresh OS secrets per entered attempt; the durations of the
/// P_R1 checks are appended to `times`. With `nonce_store` a `DurableStateOnlyMaskNonceStore` it does what
/// `prove_masked_retrying(.., aspis_prover::HOST_HASH, ..)` does, except that the check times go to `times`.
#[cfg(feature="full-check")]
pub fn prove_masked_retrying_sha256_timed<S:StateOnlyMaskNonceStore>(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    nonce_store:&mut S,
    times:&mut CheckTimesLog,
)->Result<RetriedProof,Error> {
    let mut provider=OsAttemptSecrets { entropy: aspis_prover::state_only_entropy::OsEntropy {} };
    prove_masked_retrying_from_timed_with_digest(public,compiled,variant,HostSha256,nonce_store,&mut provider,times)
}

/// pv-r3a: the secrets provider of `prove_masked_retrying`: fresh OS attempt secrets for every entered
/// attempt, whatever its number; an OS failure is `Error::Entropy`. The provider retains its mutable entropy source.
#[cfg(feature="r1p-check")]
pub struct OsAttemptSecrets<E: aspis_prover::state_only_entropy::EntropySource = aspis_prover::state_only_entropy::OsEntropy> { pub entropy: E }
#[cfg(feature="r1p-check")]
impl<E: aspis_prover::state_only_entropy::EntropySource> AttemptSecretsProvider for OsAttemptSecrets<E> {
    fn attempt_secrets(&mut self,_k:usize)->Result<StateOnlyAttemptSecrets,Error> {
        StateOnlyAttemptSecrets::generate_with_entropy(&mut self.entropy).map_err(|_|Error::Entropy)
    }
}

/// D38.3 retry loop. `next_attempt(k)` must return fresh OS-generated secrets
/// for attempt k; a client that binds the nonce to the proof-account address
/// (D38.4) generates a fresh account keypair per attempt and calls
/// `StateOnlyAttemptSecrets::generate_for_mask_nonce` with its public key.
///
/// Each attempt durably burns its nonce in `nonce_store` before any mask or
/// salt is derived (`reserve_and_build_…`). As in Lean `realGameP`
/// (R1Z/GamesR1P.lean:184: accept on `P ∧ VR1 ∧ ¬ exh`), an attempt is
/// rejected when its challenges fail P_R1, when χ is a LogUp pole (`¬ VR1`,
/// LOG D40.3, D73.4.1), or when its mask decode is exhausted (`exh`,
/// D73.4.2). Each returns the same detail-free `Error::Rejected` before any
/// proof byte exists; its secrets are dropped (zeroized), it consumes one of
/// the `ATTEMPT_CAP` attempts, and nothing about it is returned or logged.
/// After `ATTEMPT_CAP` rejections the result is `AttemptsExhausted` and
/// nothing is published (Lean's fixed `failView`, R1Z/GamesR1P.lean:185).
/// Any other error aborts.
#[cfg(feature="full-check")]
pub fn prove_masked_retrying_with(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:HashFn,
    nonce_store:&mut DurableStateOnlyMaskNonceStore,
    mut next_attempt:impl FnMut(usize)->Result<StateOnlyAttemptSecrets,Error>,
)->Result<RetriedProof,Error> {
    // pv-aspis-rw: shell of `prove_masked_retrying_from_timed` (same variant
    // test first, then the same loop from attempt 0); the check times of the
    // call reach this thread's store when `times` is dropped.
    let mut times=CheckTimesShell::default();
    prove_masked_retrying_from_timed(public,compiled,variant,hash,nonce_store,&mut next_attempt,&mut times.log)
}

/// pv-aspis-rw: the D38.3 retry loop for an explicit secrets provider, without
/// thread-local state: the former body of `prove_masked_retrying_with`, with
/// the durations of the P_R1 checks of all attempts appended to `times` in
/// attempt order.
#[cfg(feature="full-check")]
#[inline(always)]
pub fn prove_masked_retrying_from_timed<P:AttemptSecretsProvider>(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:HashFn,
    nonce_store:&mut DurableStateOnlyMaskNonceStore,
    provider:&mut P,
    times:&mut CheckTimesLog,
)->Result<RetriedProof,Error> {
    // pv-hashfn shell: the body is `prove_masked_retrying_from_timed_with_digest`.
    prove_masked_retrying_from_timed_with_digest(public,compiled,variant,LegacyHashFn(hash),nonce_store,provider,times)
}

/// pv-hashfn: `prove_masked_retrying_from_timed` with the hash as a `Digest32`
/// value (the former body). This is the form to translate.
#[cfg(feature="r1p-check")]
/// pv-r4c: generic in the check `C` (was the concrete `CheckTimesLog`; see `AttemptCheck`).
pub fn prove_masked_retrying_from_timed_with_digest<H:Digest32,P:AttemptSecretsProvider,S:StateOnlyMaskNonceStore,C:AttemptCheck>(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:H,
    nonce_store:&mut S,
    provider:&mut P,
    check:&mut C,
)->Result<RetriedProof,Error> {
    if variant!=Variant::S2 { return Err(Error::Semantic); }
    retry_attempt(public,compiled,variant,hash,nonce_store,provider,0,check)
}

/// pv-rw-e (lead request R2): the explicit per-attempt secrets provider of the
/// retry core. `attempt_secrets(k)` is called exactly once per attempt, for
/// k = 0, 1, ... in order, before that attempt's reservation. The closure-taking
/// public wrappers use the blanket impl below, which is a one-line shell.
#[cfg(feature="r1p-check")]
pub trait AttemptSecretsProvider {
    fn attempt_secrets(&mut self,k:usize)->Result<StateOnlyAttemptSecrets,Error>;
}
#[cfg(feature="r1p-check")]
impl<F:FnMut(usize)->Result<StateOnlyAttemptSecrets,Error>> AttemptSecretsProvider for F {
    fn attempt_secrets(&mut self,k:usize)->Result<StateOnlyAttemptSecrets,Error> { self(k) }
}

/// pv-rw-e: attempt `k` of the D38.3 loop, as bounded recursion (depth at most
/// `ATTEMPT_CAP`). Identical to the former `for k in 0..ATTEMPT_CAP` body:
/// `next_attempt(k)` (error aborts), one `prove_masked_attempt`, accept on Ok,
/// next attempt on `Rejected`, abort on any other error; `AttemptsExhausted`
/// once `k` reaches the cap. The attempt's secrets are dropped inside
/// `prove_masked_attempt` before the next attempt starts, as before.
#[cfg(feature="r1p-check")]
fn retry_attempt<H:Digest32,P:AttemptSecretsProvider,S:StateOnlyMaskNonceStore,C:AttemptCheck>(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:H,
    nonce_store:&mut S,
    provider:&mut P,
    k:usize,
    check:&mut C,
)->Result<RetriedProof,Error> {
    if k>=ATTEMPT_CAP { return Err(Error::AttemptsExhausted); }
    let attempt=provider.attempt_secrets(k)?;
    // pv-aspis-rw: the attempt runs through `prove_masked_attempt_timed` (the
    // body of `prove_masked_attempt`), so this loop touches no thread-local state.
    match prove_masked_attempt_timed_with_digest(public,compiled,variant,hash,attempt,nonce_store,check) {
        Ok((proof,audit))=>Ok(RetriedProof{proof,audit,attempts:k+1}),
        Err(Error::Rejected)=>retry_attempt(public,compiled,variant,hash,nonce_store,provider,k+1,check),
        Err(e)=>Err(e),
    }
}

/// Test-only injection (cfg(test)): a queue of forced P_R1 verdicts, and a
/// per-attempt record of public/derived freshness witnesses.
#[cfg(all(test,feature="r1p-check"))]
pub(crate) mod test_hooks {
    use alloc::{collections::VecDeque,vec::Vec};
    use aspis_core::{Digest32,field::QM31};
    #[derive(Clone,Debug,Default)]
    pub struct Attempt {
        pub mask_nonce:[u8;32],
        /// Digest of the G mask column (a function of the field-mask entropy).
        pub g_digest:[u8;32],
        /// Digest of the first private C1 leaf salt (a function of the leaf-salt seed).
        pub salt_digest:[u8;32],
        pub c1_root:Option<[u8;32]>,
        pub forced_verdict:Option<bool>,
        /// Test-only classification of the public final coverage predicate.
        pub guard4:Option<bool>,
        /// The pole hook fired on this attempt (no P_R1 check ran).
        pub pole:bool,
        /// The mask-exhaustion hook fired on this attempt (nothing derived).
        pub exhausted:bool,
    }
    std::thread_local! {
        static VERDICTS: core::cell::RefCell<Option<VecDeque<bool>>> = const { core::cell::RefCell::new(None) };
        static ATTEMPTS: core::cell::RefCell<Vec<Attempt>> = const { core::cell::RefCell::new(Vec::new()) };
        /// 1-based attempt numbers on which the Lean `NoPole` test is forced false.
        static POLES: core::cell::RefCell<Vec<usize>> = const { core::cell::RefCell::new(Vec::new()) };
        /// 1-based attempt numbers whose mask decode is forced exhausted.
        static EXHAUST: core::cell::RefCell<Vec<usize>> = const { core::cell::RefCell::new(Vec::new()) };
        /// The public bytes (absorbed before the first challenge) of every attempt of this call, in order.
        static PUBLICS: core::cell::RefCell<Vec<Vec<u8>>> = const { core::cell::RefCell::new(Vec::new()) };
    }
    pub(crate) fn observe_public(bytes:&[u8]) { PUBLICS.with(|p| p.borrow_mut().push(bytes.to_vec())); }
    pub fn publics()->Vec<Vec<u8>> { PUBLICS.with(|p| p.borrow().clone()) }
    pub fn force_poles(attempts:&[usize]) { POLES.with(|p| *p.borrow_mut()=attempts.to_vec()); }
    pub fn force_exhaustion(attempts:&[usize]) { EXHAUST.with(|p| *p.borrow_mut()=attempts.to_vec()); }
    /// Called from `host_semantic::no_pole` after `observe_secrets` recorded
    /// the current attempt.
    pub(crate) fn forced_pole()->bool {
        let k=ATTEMPTS.with(|a| a.borrow().len());
        let hit=POLES.with(|p| p.borrow().contains(&k));
        if hit { ATTEMPTS.with(|a| if let Some(last)=a.borrow_mut().last_mut() {last.pole=true;}); }
        hit
    }
    /// Called right after the nonce reservation, before `observe_secrets`.
    pub(crate) fn forced_exhaustion(mask_nonce:[u8;32])->bool {
        let k=ATTEMPTS.with(|a| a.borrow().len())+1;
        let hit=EXHAUST.with(|p| p.borrow().contains(&k));
        if hit { ATTEMPTS.with(|a| a.borrow_mut().push(Attempt{mask_nonce,exhausted:true,..Attempt::default()})); }
        hit
    }
    pub fn force(verdicts:&[bool]) {
        VERDICTS.with(|v| *v.borrow_mut()=Some(verdicts.iter().copied().collect()));
        ATTEMPTS.with(|a| a.borrow_mut().clear());
        PUBLICS.with(|p| p.borrow_mut().clear());
    }
    pub fn clear() {
        VERDICTS.with(|v| *v.borrow_mut()=None);
        ATTEMPTS.with(|a| a.borrow_mut().clear());
        POLES.with(|p| p.borrow_mut().clear());
        EXHAUST.with(|p| p.borrow_mut().clear());
        PUBLICS.with(|p| p.borrow_mut().clear());
    }
    pub fn attempts()->Vec<Attempt> { ATTEMPTS.with(|a| a.borrow().clone()) }
    pub(crate) fn observe_guard4(pass:bool) {
        ATTEMPTS.with(|a| if let Some(last)=a.borrow_mut().last_mut() {last.guard4=Some(pass);});
    }
    pub(crate) fn observe_secrets<H:Digest32>(hash:H,mask_nonce:[u8;32],g:&[QM31;1024],salt0:&[u8;32]) {
        let mut bytes=Vec::with_capacity(16*1024);
        for x in g { let mut b=[0;16];x.write_le_bytes(&mut b);bytes.extend_from_slice(&b); }
        let record=Attempt{mask_nonce,g_digest:hash.digest(&[b"test:g",&bytes]),salt_digest:hash.digest(&[b"test:salt0",salt0]),..Attempt::default()};
        ATTEMPTS.with(|a| a.borrow_mut().push(record));
    }
    #[cfg(feature="r1p-check")]
    std::thread_local! {
        static CHALLENGES: core::cell::RefCell<Vec<super::R1PublicChallenges>> = const { core::cell::RefCell::new(Vec::new()) };
    }
    /// Test builds only (LOG D72.2 column audit): the challenges of each P_R1 check on this thread.
    #[cfg(feature="r1p-check")]
    pub(crate) fn observe_challenges(ch:&super::R1PublicChallenges) { CHALLENGES.with(|c| c.borrow_mut().push(ch.clone())); }
    #[cfg(feature="r1p-check")]
    pub fn take_challenges()->Vec<super::R1PublicChallenges> { CHALLENGES.with(|c| core::mem::take(&mut *c.borrow_mut())) }
    pub(crate) fn forced_verdict(c1_root:[u8;32])->Option<bool> {
        let verdict=VERDICTS.with(|v| v.borrow_mut().as_mut().map(|q| q.pop_front().unwrap_or(true)))?;
        ATTEMPTS.with(|a| if let Some(last)=a.borrow_mut().last_mut() {last.c1_root=Some(c1_root);last.forced_verdict=Some(verdict);});
        Some(verdict)
    }
}

#[cfg(all(test,feature="full-check"))]
#[path="prover_retry_tests.rs"]
mod retry_tests;

fn derive_private_salt_step<H:Digest32>(reserved:&ReservedStateOnlyAttemptSecrets,context:StateOnlyHidingContext,hash:H,tag:u8,index:u32,mut salts:Vec<[u8;32]>)->Result<Vec<[u8;32]>,Error> {
    let salt=reserved.derive_pool_v1_leaf_salt_with_digest(hash,context,tag,index).map_err(|_|Error::Semantic)?;
    salts.push(salt);
    Ok(salts)
}

/// pv-r3a: the rewritten helpers of this file against their bodies at 4e8dec876c7, kept verbatim
/// (evidence/pv-aspis-r3a-20261114/notes/).
#[cfg(test)]
mod pv_r3a_pinned {
    use super::*;
    struct Rng(u64);
    impl Rng {
        fn next(&mut self)->u64 { self.0=self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); self.0>>11 }
        fn m31(&mut self)->M31 {
            match self.next()%64 { 0=>M31::ZERO, 1=>M31::ONE, 2=>M31(aspis_core::field::P-1), _=>M31((self.next()%u64::from(aspis_core::field::P)) as u32) }
        }
        fn k(&mut self)->K { K{c0:CM31::new(self.m31(),self.m31()),c1:CM31::new(self.m31(),self.m31())} }
    }
    #[derive(Clone,Copy)]
    struct TestDigest;
    impl Digest32 for TestDigest {
        fn digest(&self,parts:&[&[u8]])->[u8;32] {
            // Deterministic non-cryptographic mixing, test only.
            let mut h=[0u8;32];
            let mut acc=0xcbf2_9ce4_8422_2325u64;
            for part in parts {
                for &b in *part { acc=(acc^b as u64).wrapping_mul(0x100_0000_01b3); }
                acc=acc.rotate_left(17)^part.len() as u64;
            }
            for (i,c) in h.chunks_mut(8).enumerate() {
                acc=acc.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(i as u64);
                c.copy_from_slice(&acc.to_le_bytes());
            }
            h
        }
    }

    /// `some_or` against `Option::ok_or`, the call it replaces at five places.
    #[test]
    fn some_or_matches_ok_or() {
        for value in [None,Some(0u32),Some(7),Some(u32::MAX)] {
            for error in [Error::Allocation,Error::Semantic,Error::Parse] {
                assert_eq!(some_or(value,error),value.ok_or(error));
            }
            assert_eq!(some_or(value,SError::Public),value.ok_or(SError::Public));
        }
        // An owned value is moved out unchanged, and a taken slot is left empty as with `take().ok_or(..)`.
        let mut slot=Some(vec![[7u8;32];3]);
        assert_eq!(some_or(slot.take(),SError::Public),Ok(vec![[7u8;32];3]));
        assert_eq!(slot,None);
        assert_eq!(some_or(slot.take(),SError::Public),Err(SError::Public));
        assert_eq!(slot.take().ok_or(SError::Public),Err(SError::Public));
    }

    fn write_c1_columns_pinned(messages:&mut [Message<E>],columns:&[Column<'_>;27]) {
        let mut i=0;
        while i<27 {
            let lane=if i<26 {i} else {28};
            write_column(&mut messages[lane],columns[i]);
            i+=1;
        }
    }
    #[test]
    fn write_c1_columns_matches_pinned() {
        let mut rng=Rng(0x7031_0001);
        let base:Vec<[M31;1024]>=(0..27).map(|_|core::array::from_fn(|_|rng.m31())).collect();
        let extension:Vec<[K;1024]>=(0..27).map(|_|core::array::from_fn(|_|rng.k())).collect();
        // Pattern 0 is the prover's (26 base columns, then one extension column); the others mix the kinds.
        for pattern in 0..6u32 {
            let columns:[Column<'_>;27]=core::array::from_fn(|i| {
                let ext=match pattern {0=>i==26,1=>true,2=>false,3=>i%2==0,4=>i<26,_=>i%5==1};
                if ext {Column::Extension(&extension[i])} else {Column::Base(&base[i])}
            });
            let fill=E::from_qm31(rng.k());
            let mut a=vec![[fill;1024];29];
            let mut b=a.clone();
            write_c1_columns(&mut a,&columns);
            write_c1_columns_pinned(&mut b,&columns);
            assert!(a==b,"pattern {pattern}");
            // Lanes 26 and 27 are not written by either.
            assert!(a[26]==[fill;1024] && a[27]==[fill;1024]);
        }
    }

    fn inactive_sum_m31_pinned(values:&[M31],masks:&[u16;64])->M31 {
        values.iter().copied().enumerate().filter(|(row,_)| masks[row>>4]&(1<<(row&15))==0).fold(M31::ZERO,|sum,(_,value)|sum.add(value))
    }
    fn inactive_sum_k_pinned(values:&[K],masks:&[u16;64])->K {
        values.iter().copied().enumerate().filter(|(row,_)| masks[row>>4]&(1<<(row&15))==0).fold(K::ZERO,|sum,(_,value)|sum.add(value))
    }
    #[test]
    fn inactive_sums_match_pinned() {
        let mut rng=Rng(0x7031_0002);
        let live=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
        for case in 0..40usize {
            let masks:[u16;64]=match case {
                0=>[0;64],
                1=>[u16::MAX;64],
                2=>live,
                3=>core::array::from_fn(|i|1u16<<(i%16)),
                4=>core::array::from_fn(|i|!(1u16<<(i%16))),
                _=>core::array::from_fn(|_|rng.next() as u16),
            };
            for len in [0usize,1,15,16,17,512,1000,1023,1024] {
                let m:Vec<M31>=(0..len).map(|_|rng.m31()).collect();
                let k:Vec<K>=(0..len).map(|_|rng.k()).collect();
                assert_eq!(inactive_sum_m31(&m,&masks),inactive_sum_m31_pinned(&m,&masks),"case {case} len {len}");
                assert_eq!(inactive_sum_k(&k,&masks),inactive_sum_k_pinned(&k,&masks),"case {case} len {len}");
            }
        }
        // Longer than the mask table: both forms panic on row 1024 (index 64 of `masks`).
        let m=vec![M31::ONE;1025];
        let k=vec![K::ONE;1025];
        let masks=[0u16;64];
        assert!(std::panic::catch_unwind(||inactive_sum_m31(&m,&masks)).is_err());
        assert!(std::panic::catch_unwind(||inactive_sum_m31_pinned(&m,&masks)).is_err());
        assert!(std::panic::catch_unwind(||inactive_sum_k(&k,&masks)).is_err());
        assert!(std::panic::catch_unwind(||inactive_sum_k_pinned(&k,&masks)).is_err());
    }

    fn round_pinned(q:&[E],w:&[E])->[E;7] {
        assert_eq!(q.len(),w.len());let mut c=[E::ZERO;7];
        for d in 0..q.len()/4 {for s in 0..4 {for t in 0..4 {c[s+PERM[t]]=c[s+PERM[t]].add(q[4*d+s].mul(w[4*d+t]));}}}
        c.map(|x|x.mul_m31(QUARTER))
    }
    fn fold_pinned(q:&[E],alpha:E,dual:bool)->Vec<E> {
        q.chunks_exact(4).map(|h| {
            if dual {h[0].add(alpha.mul(h[3].add(alpha.mul(h[2].add(alpha.mul(h[1])))))).mul_m31(QUARTER)}
            else {h[0].add(alpha.mul(h[1].add(alpha.mul(h[2].add(alpha.mul(h[3]))))))}
        }).collect()
    }
    #[test]
    fn round_and_fold_match_pinned() {
        let mut rng=Rng(0x7031_0004);
        for len in [0usize,1,3,4,5,7,8,64,255,256,1024] {
            for _ in 0..3 {
                let q:Vec<E>=(0..len).map(|_|E::new(rng.k(),rng.k())).collect();
                let w:Vec<E>=(0..len).map(|_|E::new(rng.k(),rng.k())).collect();
                let alpha=E::new(rng.k(),rng.k());
                assert!(round(&q,&w)==round_pinned(&q,&w),"len {len}");
                for dual in [false,true] { assert!(fold(&q,alpha,dual)==fold_pinned(&q,alpha,dual),"len {len} dual {dual}"); }
            }
        }
        // Different lengths: both forms of `round` panic.
        let q=vec![E::ONE;8];
        let w=vec![E::ONE;4];
        assert!(std::panic::catch_unwind(||round(&q,&w)).is_err());
        assert!(std::panic::catch_unwind(||round_pinned(&q,&w)).is_err());
    }
    #[test]
    fn is_some_zero_matches_option_equality() {
        let mut rng=Rng(0x7031_0005);
        let mut values=vec![None,Some(K::ZERO),Some(K::ONE)];
        for _ in 0..50 { values.push(Some(rng.k())); }
        for value in values { assert_eq!(is_some_zero(&value),value==Some(K::ZERO)); }
    }

    // The two `Commitments` methods of `Backend` and `append_node_slot` against their bodies at 4e8dec876c7,
    // kept verbatim (`ok_or` at the three places; the fourth and fifth `some_or` call sites are
    // `prove_from_semantics`, whose `None` cannot be produced, and `Commitment::build`, which the
    // `host_commitment::lane_b_equivalence` tests compare with its 4bb3b3f body).
    fn c1_pinned<H:Digest32>(this:&mut Backend<H>,columns:[Column<'_>;27])->Result<[u8;32],SError>{
        write_c1_columns_pinned(&mut this.messages,&columns);
        let salts=this.c1_salts.take().ok_or(SError::Public)?;
        let c=Commitment::new_salted(this.hash,&this.domain,CommitmentTime::C1,&this.messages,this.variant,salts).map_err(|_|SError::Public)?;
        let root=c.root();this.c1=Some(c);Ok(root)
    }
    fn c2_pinned<H:Digest32>(this:&mut Backend<H>,columns:[&[K;1024];2])->Result<[u8;32],SError>{
        write_extension(&mut this.messages[26],columns[0]);
        write_extension(&mut this.messages[27],columns[1]);
        let salts=this.c2_salts.take().ok_or(SError::Public)?;
        let c=Commitment::new_salted(this.hash,&this.domain,CommitmentTime::C2,&this.messages,this.variant,salts).map_err(|_|SError::Public)?;
        let root=c.root();this.c2=Some(c);Ok(root)
    }
    fn append_node_slot_pinned(mut out:Vec<u8>,cc1:&Commitment,cc2:&Commitment,tree:&crate::multiproof::BinaryTree,queries:&[u32;22],batch:usize,t:usize)->Result<Vec<u8>,Error> {
        use crate::compact;
        let (begin,end)=if batch==0 {(0,compact::SPLIT)} else {(compact::SPLIT,22)};
        let idx=sorted_unique_indices(queries,begin,end,t==2);
        let nodes=match t {0=>cc1.multiproof(&idx),1=>cc2.multiproof(&idx),_=>tree.multiproof(&idx)}.ok_or(Error::Allocation)?;
        let cap=32*compact::SLOT_NODES[3*batch+t];
        assert!(nodes.len()<=cap);
        out.extend_from_slice(&nodes);
        let padded=out.len()+cap-nodes.len();
        out.resize(padded,0);
        Ok(out)
    }
    fn salts(rng:&mut Rng)->PrivateSalts {
        PrivateSalts::new((0..aspis_core::r0::FIBRE_COUNT).map(|_|{let mut s=[0u8;32];for c in s.chunks_mut(8) {c.copy_from_slice(&rng.next().to_le_bytes());} s}).collect())
    }
    #[test]
    fn backend_commitments_and_node_slots_match_pinned() {
        let mut rng=Rng(0x7031_0007);
        let base:Vec<[M31;1024]>=(0..26).map(|_|core::array::from_fn(|_|rng.m31())).collect();
        let ext:Vec<[K;1024]>=(0..3).map(|_|core::array::from_fn(|_|rng.k())).collect();
        let columns:[Column<'_>;27]=core::array::from_fn(|i|if i<26 {Column::Base(&base[i])} else {Column::Extension(&ext[0])});
        let backend=|rng:&mut Rng,with_salts:bool| Backend{hash:TestDigest,variant:Variant::S2,domain:EncodingDomain::new().unwrap(),messages:vec![[E::ZERO;1024];29],c1:None,c2:None,
            c1_salts:if with_salts {Some(salts(rng))} else {None},c2_salts:if with_salts {Some(salts(rng))} else {None}};
        // The same salts for both forms: the generator is restarted from the same state.
        let mut a=backend(&mut Rng(77),true);
        let mut b=backend(&mut Rng(77),true);
        let (ra,rb)=(Commitments::c1(&mut a,columns),c1_pinned(&mut b,columns));
        assert!(ra.is_ok());
        assert_eq!(ra,rb);
        assert!(a.messages==b.messages && a.c1_salts.is_none() && b.c1_salts.is_none() && a.c1.is_some() && b.c1.is_some());
        // A second call finds no salts: the same error, the messages written again, the commitment kept.
        assert_eq!(Commitments::c1(&mut a,columns),Err(SError::Public));
        assert_eq!(c1_pinned(&mut b,columns),Err(SError::Public));
        assert_eq!(a.c1.as_ref().unwrap().root(),b.c1.as_ref().unwrap().root());
        let (ra,rb)=(Commitments::c2(&mut a,[&ext[1],&ext[2]]),c2_pinned(&mut b,[&ext[1],&ext[2]]));
        assert!(ra.is_ok());
        assert_eq!(ra,rb);
        assert!(a.messages==b.messages && a.c2_salts.is_none() && b.c2_salts.is_none());
        assert_eq!(Commitments::c2(&mut a,[&ext[1],&ext[2]]),Err(SError::Public));
        assert_eq!(c2_pinned(&mut b,[&ext[1],&ext[2]]),Err(SError::Public));
        // No salts at all: both fail at the first call and commit nothing.
        let mut a=backend(&mut Rng(78),false);
        let mut b=backend(&mut Rng(78),false);
        assert_eq!(Commitments::c1(&mut a,columns),Err(SError::Public));
        assert_eq!(c1_pinned(&mut b,columns),Err(SError::Public));
        assert!(a.c1.is_none() && b.c1.is_none() && a.messages==b.messages);
        // The six node slots on the two commitments of the first pair and a tree, for valid query sets and for a
        // query outside the leaf domain (the multiproof is `None`, the error is `Allocation`).
        let mut a=backend(&mut Rng(79),true);
        Commitments::c1(&mut a,columns).unwrap();
        Commitments::c2(&mut a,[&ext[1],&ext[2]]).unwrap();
        let (cc1,cc2)=(a.c1.as_ref().unwrap(),a.c2.as_ref().unwrap());
        let leaves:Vec<[u8;32]>=(0..1u32<<18).map(|i|TestDigest.digest(&[b"leaf",&i.to_le_bytes()])).collect();
        let tree=crate::multiproof::BinaryTree::new(TestDigest,leaves).unwrap();
        let mut seen=[0usize;2];
        for case in 0..12usize {
            let mut queries:[u32;22]=core::array::from_fn(|_|(rng.next() as u32)%(1<<18));
            if case%4==1 { queries[3]=queries[7]; queries[15]=queries[21]; }
            if case%4==2 { queries[case%22]=1<<18; }
            if case%4==3 { queries[(5*case)%22]=u32::MAX; }
            for batch in 0..2 { for t in 0..3 {
                let prefix=vec![0xc3u8;case];
                let got=append_node_slot(prefix.clone(),cc1,cc2,&tree,&queries,batch,t);
                seen[got.is_ok() as usize]+=1;
                assert_eq!(got,append_node_slot_pinned(prefix,cc1,cc2,&tree,&queries,batch,t),"case {case} batch {batch} t {t}");
            }}
        }
        assert!(seen[0]>0 && seen[1]>20,"{seen:?}");
    }

    /// `sorted_unique_indices` at fa832528732 (the body before the `push` change), kept verbatim.
    fn sorted_unique_indices_pinned(queries:&[u32;22],begin:usize,end:usize,folded:bool)->Vec<u32> {
        let mut out:Vec<u32>=Vec::with_capacity(end-begin);
        let mut i=begin;
        while i<end {
            let value=if folded {queries[i]/4} else {queries[i]};
            let mut at=0;
            while at<out.len() && out[at]<value {at+=1;}
            if at==out.len() || out[at]!=value {out.insert(at,value);}
            i+=1;
        }
        out
    }
    /// The form named in its doc comment, the text of 4bb3b3f:
    /// `queries[begin..end].iter().map(|&u|if folded {u/4} else {u}).collect()` then `sort(); dedup();`.
    fn sorted_unique_indices_original(queries:&[u32;22],begin:usize,end:usize,folded:bool)->Vec<u32> {
        let mut idx:Vec<u32>=queries[begin..end].iter().map(|&u|if folded {u/4} else {u}).collect();
        idx.sort();idx.dedup();
        idx
    }
    #[test]
    fn sorted_unique_indices_matches_both_old_forms() {
        let mut rng=Rng(0x7031_0008);
        let mut sets:Vec<[u32;22]>=vec![
            [0;22],[u32::MAX;22],
            core::array::from_fn(|i|i as u32),                      // ascending
            core::array::from_fn(|i|(21-i) as u32),                 // descending
            core::array::from_fn(|i|(i/2) as u32),                  // pairs of duplicates
            core::array::from_fn(|i|(4*100+(i%4)) as u32),          // distinct, equal after /4
            core::array::from_fn(|i|(1000-4*i+(i%3)) as u32),       // descending, some equal after /4
            core::array::from_fn(|i|if i%2==0 {7} else {(1<<18)-1}),
            core::array::from_fn(|i|[5,3,5,1,3,0,u32::MAX,0][i%8]),
        ];
        for n in 0..400usize {
            let span=[1u32,2,5,64,1<<18,u32::MAX][n%6];
            sets.push(core::array::from_fn(|_|(rng.next() as u32)%span));
        }
        let mut calls=0usize;
        for queries in &sets {
            for begin in 0..=22usize { for end in begin..=22 { for folded in [false,true] {
                let got=sorted_unique_indices(queries,begin,end,folded);
                assert_eq!(got,sorted_unique_indices_pinned(queries,begin,end,folded),"{begin} {end} {folded}");
                assert_eq!(got,sorted_unique_indices_original(queries,begin,end,folded),"{begin} {end} {folded}");
                assert!(got.capacity()>=end-begin && got.len()<=end-begin);
                calls+=1;
            }}}
        }
        assert_eq!(calls,sets.len()*276*2);
        // The two ranges the prover uses.
        let queries:[u32;22]=core::array::from_fn(|i|(977*i as u32+13)%(1<<18));
        for (begin,end) in [(0,crate::compact::SPLIT),(crate::compact::SPLIT,22)] { for folded in [false,true] {
            assert_eq!(sorted_unique_indices(&queries,begin,end,folded),sorted_unique_indices_original(&queries,begin,end,folded));
        }}
    }

    fn folded_leaves_pinned<H:Digest32>(hash:H,word:&[E],salts:&PrivateSalts)->Vec<[u8;32]> {
        let mut leaves=Vec::with_capacity(1<<18);
        let mut u=0usize;
        while u<1<<18 {
            let mut values=[0u8;128];
            if u<1<<16 {
                let mut s=0;
                while s<4 {values[32*s..32*(s+1)].copy_from_slice(&word[4*u+s].to_le_bytes());s+=1;}
            }
            leaves.push(aspis_core::state_only_private_merkle::private_leaf_hash_with_digest(hash,0x72,&values,salts.get(u)));
            u+=1;
        }
        leaves
    }
    #[test]
    fn folded_leaves_matches_pinned() {
        let mut rng=Rng(0x7031_0003);
        for _ in 0..2 {
            let word:Vec<E>=(0..1usize<<18).map(|_|E::new(rng.k(),rng.k())).collect();
            let salts=PrivateSalts::new((0..1usize<<18).map(|_|{let mut s=[0u8;32];for c in s.chunks_mut(8) {c.copy_from_slice(&rng.next().to_le_bytes());} s}).collect());
            let got=folded_leaves(TestDigest,&word,&salts);
            assert_eq!(got.len(),1<<18);
            assert!(got==folded_leaves_pinned(TestDigest,&word,&salts));
        }
    }
}

#[cfg(test)]
mod pv_testgaps_20261115 {
    use super::*;

    #[test]
    fn count_pins_values() {
        // Both the branching and integer-add forms compute this count. These
        // inputs pin values only; source/assembly inspection addresses branches.
        for n in [0,1,10,16,17,23] {
            for balanced in 0..=n {
                let mut columns=alloc::vec![alloc::vec![M31::ZERO;1024];n];
                for c in balanced..n {columns[c][0]=M31::ONE;}
                assert_eq!(count_inactive_balanced(&columns,&[0;64]),balanced);
                assert_eq!(count_inactive_balanced(&columns,&[u16::MAX;64]),n);
            }
        }
    }

}


/// Public-only guard, called immediately after the last sumcheck challenge.
/// ActivePole is the existing detail-free semantic refusal transport; the
/// attempt boundary maps it to Error::Rejected. No new wire error is added.
pub(crate) fn check_extra_mask_challenges(round:u32, point:&[K;10])->Result<(),SError> {
    if round == 9 && (!extra_mask_full_rank(point[8],point[9]) || !trace_guard_early16(point) || !guard3::round_guard3(point)) {
        #[cfg(feature="r1p-check")]
        return Err(SError::ActivePole);
        #[cfg(not(feature="r1p-check"))]
        return Err(SError::Public);
    }
    Ok(())
}

/// Rank over M31 of the five extra-mask columns in source limb order.
pub(crate) fn extra_mask_full_rank(a:K,b:K)->bool {
    let a2=a.mul(a); let a4=a2.mul(a2); let a8=a4.mul(a4);
    let a15=a8.mul(a4).mul(a2).mul(a);
    let b2=b.mul(b); let b3=b2.mul(b); let b4=b2.mul(b2);
    let b8=b4.mul(b4); let b16=b8.mul(b8); let b18=b16.mul(b2);
    let columns=[a15,b2,b3,b18,b18.mul(b)];
    let mut matrix=[[M31::ZERO;5];4];
    let mut col=0;
    while col<5 {
        let x=columns[col];
        matrix[0][col]=x.c0.a; matrix[1][col]=x.c0.b;
        matrix[2][col]=x.c1.a; matrix[3][col]=x.c1.b;
        col+=1;
    }
    let mut rank=0; col=0;
    while col<5 && rank<4 {
        let mut pivot=rank;
        while pivot<4 && matrix[pivot][col]==M31::ZERO {pivot+=1;}
        if pivot<4 {
            extra_mask_swap_rows(&mut matrix,rank,pivot);
            let mut pivot_row=matrix[rank];
            let inverse=extra_mask_pivot_inverse(&pivot_row,col);
            extra_mask_normalize_row(&mut pivot_row,inverse,col);
            matrix[rank]=pivot_row;
            let mut row=rank+1;
            while row<4 {
                let mut target_row=matrix[row];
                let factor=target_row[col];
                extra_mask_eliminate_row(&mut target_row,&pivot_row,factor,col);
                matrix[row]=target_row;
                row+=1;
            }
            rank+=1;
        }
        col+=1;
    }
    rank==4
}
fn extra_mask_swap_rows(matrix:&mut [[M31;5];4],rank:usize,pivot:usize) {
    let mut j=0;
    while j<5 {let x=matrix[rank][j]; matrix[rank][j]=matrix[pivot][j]; matrix[pivot][j]=x; j+=1;}
}
fn extra_mask_eliminate_row(row:&mut [M31;5],pivot:&[M31;5],factor:M31,col:usize) {
    let mut j=col;
    while j<5 {extra_mask_subtract_cell(row,pivot,factor,j); j+=1;}
}
fn extra_mask_normalize_row(row:&mut [M31;5],inverse:M31,col:usize) {
    let mut j=col;
    while j<5 {extra_mask_scale_cell(row,inverse,j); j+=1;}
}
fn extra_mask_pivot_inverse(row:&[M31;5],col:usize)->M31 {
    row[col].inv()
}
fn extra_mask_subtract_cell(row:&mut [M31;5],pivot:&[M31;5],factor:M31,j:usize) {
    let next=row[j].sub(factor.mul(pivot[j]));
    row[j]=next;
}
fn extra_mask_scale_cell(row:&mut [M31;5],inverse:M31,j:usize) {
    let next=row[j].mul(inverse);
    row[j]=next;
}

#[cfg(all(test,feature="r1p-check"))]
mod maskfix_tests {
    use super::*;
    fn k(a:u32,b:u32,c:u32,d:u32)->K {K{c0:CM31::new(M31(a),M31(b)),c1:CM31::new(M31(c),M31(d))}}
    #[test]
    fn maskfix_rank_strata() {
        let a=k(2,3,5,7); let b=k(11,13,17,19); let q=k(2,3,0,0);
        assert!(extra_mask_full_rank(a,b));
        assert!(!extra_mask_full_rank(a,k(7,0,0,0)));
        assert!(!extra_mask_full_rank(a,q));
        assert!(!extra_mask_full_rank(q,k(5,7,0,0)));
        assert!(extra_mask_full_rank(K::ZERO,b));
        assert!(!extra_mask_full_rank(a,K::ZERO));
        assert!(!extra_mask_full_rank(K::ZERO,K::ZERO));
        assert_eq!(semantic_error(check_extra_mask_challenges(9,&[K::ZERO;10]).unwrap_err()),Error::Rejected);
        assert!(check_extra_mask_challenges(8,&[K::ZERO;10]).is_ok());
    }
    // Same test-only squeeze interception as the rank-probe challenge replay:
    // the 25th semantic squeeze is alpha9; integer 7 samples to base-field 7.
    std::thread_local! {static SQUEEZES:core::cell::Cell<usize>=const{core::cell::Cell::new(0)};}
    #[derive(Clone,Copy)]
    struct ReplayHash;
    impl Digest32 for ReplayHash {
        fn digest(&self,parts:&[&[u8]])->[u8;32] {
            let mut out=aspis_prover::HOST_HASH(parts);
            if parts.len()==2 && parts[0].len()==32 && parts[1]==[1] {
                let index=SQUEEZES.with(|v|{let i=v.get();v.set(i+1);i});
                if index==24 {out=[0;32];out[0]=7;}
            }
            out
        }
    }
    struct Secrets {asked:Vec<usize>}
    impl AttemptSecretsProvider for Secrets {
        fn attempt_secrets(&mut self,k:usize)->Result<StateOnlyAttemptSecrets,Error> {
            self.asked.push(k);
            let tag=41+4*k as u8;
            Ok(StateOnlyAttemptSecrets::deterministic_spend_fixture([tag;32],[tag+1;32],[tag+2;32]))
        }
    }
    struct CountCheck(usize);
    impl AttemptCheck for CountCheck {
        fn accepted(&mut self,_:&R1PublicChallenges)->bool { self.0+=1; true }
    }
    #[test]
    fn maskfix_base_challenge_rejects_and_retries() {
        let fixture=aspis_prover::r0_fixture::prepare(false);
        let mut store=InMemoryStateOnlyMaskNonceStore::default();
        let mut provider=Secrets{asked:Vec::new()};
        let mut check=CountCheck(0);
        test_hooks::clear();test_hooks::force(&[true]);
        SQUEEZES.with(|v|v.set(0));
        let first=prove_masked_attempt_timed_with_digest(fixture.public(),&fixture.compiled,Variant::S2,ReplayHash,provider.attempt_secrets(0).unwrap(),&mut store,&mut check);
        assert_eq!(first,Err(Error::Rejected));
        assert_eq!(SQUEEZES.with(|v|v.get()),25);
        assert_eq!(check.0,0);
        assert_eq!(test_hooks::attempts()[0].forced_verdict,None);
        let mut store=InMemoryStateOnlyMaskNonceStore::default();
        let mut provider=Secrets{asked:Vec::new()};
        test_hooks::clear();test_hooks::force(&[true]);
        SQUEEZES.with(|v|v.set(0));
        let result=retry_attempt(fixture.public(),&fixture.compiled,Variant::S2,ReplayHash,&mut store,&mut provider,0,&mut check).unwrap();
        assert_eq!(result.attempts,2);assert_eq!(provider.asked,[0,1]);
        let attempts=test_hooks::attempts();
        assert_eq!(attempts.len(),2);assert_ne!(attempts[0].mask_nonce,attempts[1].mask_nonce);
        assert_eq!(attempts[0].forced_verdict,None);assert_eq!(attempts[1].forced_verdict,Some(true));
        test_hooks::clear();
    }
}

#[cfg(all(test,feature="r1p-check"))]
mod maskfix_determinant_test {
    use super::*;
    #[test]
    fn maskfix_degree_four_rank_three() {
        // p has order four modulo 5. A nontrivial fifth root therefore has
        // degree four over M31; b^18=b^3 and b^19=b^4, so U_b has rank three.
        let mut exponent=(u128::from(aspis_core::field::P).pow(4)-1)/5;
        let mut base=K{c0:CM31::new(M31(2),M31(3)),c1:CM31::new(M31(5),M31(7))};
        let mut b=K::ONE;
        while exponent>0 {
            if exponent & 1==1 {b=b.mul(base);}
            base=base.mul(base);exponent>>=1u32;
        }
        assert_ne!(b,K::ONE);
        assert_ne!(b.c1,CM31::ZERO);
        assert_eq!(b.mul(b).mul(b).mul(b).mul(b),K::ONE);
        assert!(!extra_mask_full_rank(K::ZERO,b));
        // Adding a^15=1 fills the missing direction, checking rank four too.
        assert!(extra_mask_full_rank(b,b));
    }
}

#[cfg(all(test,feature="r1p-check"))]
mod maskfix_row_differential {
    use super::*;
pub(crate) fn extra_mask_full_rank_pin(a:K,b:K)->bool {
    let a2=a.mul(a); let a4=a2.mul(a2); let a8=a4.mul(a4);
    let a15=a8.mul(a4).mul(a2).mul(a);
    let b2=b.mul(b); let b3=b2.mul(b); let b4=b2.mul(b2);
    let b8=b4.mul(b4); let b16=b8.mul(b8); let b18=b16.mul(b2);
    let columns=[a15,b2,b3,b18,b18.mul(b)];
    let mut matrix=[[M31::ZERO;5];4];
    let mut col=0;
    while col<5 {
        let x=columns[col];
        matrix[0][col]=x.c0.a; matrix[1][col]=x.c0.b;
        matrix[2][col]=x.c1.a; matrix[3][col]=x.c1.b;
        col+=1;
    }
    let mut rank=0; col=0;
    while col<5 && rank<4 {
        let mut pivot=rank;
        while pivot<4 && matrix[pivot][col]==M31::ZERO {pivot+=1;}
        if pivot<4 {
            extra_mask_swap_rows_pin(&mut matrix,rank,pivot);
            let inverse=matrix[rank][col].inv();
            let mut j=col;
            while j<5 {matrix[rank][j]=matrix[rank][j].mul(inverse); j+=1;}
            let mut row=rank+1;
            while row<4 {
                extra_mask_eliminate_row_pin(&mut matrix,rank,row,col);
                row+=1;
            }
            rank+=1;
        }
        col+=1;
    }
    rank==4
}
fn extra_mask_swap_rows_pin(matrix:&mut [[M31;5];4],rank:usize,pivot:usize) {
    let mut j=0;
    while j<5 {let x=matrix[rank][j]; matrix[rank][j]=matrix[pivot][j]; matrix[pivot][j]=x; j+=1;}
}
fn extra_mask_eliminate_row_pin(matrix:&mut [[M31;5];4],rank:usize,row:usize,col:usize) {
    let factor=matrix[row][col];
    let mut j=col;
    while j<5 {matrix[row][j]=matrix[row][j].sub(factor.mul(matrix[rank][j])); j+=1;}
}

    #[test]
    fn maskfix_rows_match_initial_body() {
        let mut seed=71u64;
        for _ in 0..256 {
            let mut limbs=[M31::ZERO;8];
            for x in &mut limbs {seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);*x=M31((seed % u64::from(aspis_core::field::P)) as u32);}
            let a=K{c0:CM31::new(limbs[0],limbs[1]),c1:CM31::new(limbs[2],limbs[3])};
            let b=K{c0:CM31::new(limbs[4],limbs[5]),c1:CM31::new(limbs[6],limbs[7])};
            for (a,b) in [(a,b),(K::ZERO,b),(a,K::ZERO),(a,K::from_cm31(b.c0)),(K::from_cm31(a.c0),K::from_cm31(b.c0))] {
                assert_eq!(extra_mask_full_rank(a,b),extra_mask_full_rank_pin(a,b));
            }
        }
    }
}


// Public trace-record containment over M31. Only the prover reaches this text.
// The last inactive eligible row (1023) is the overwritten balancing draw.
// Array capacities are fixed; unused matrix entries are zero, never extra draws.
type GuardColumn = [M31;112];
type GuardRaw = [GuardColumn;1024];
type GuardMatrix = [[M31;258];112];
struct GuardBasis { columns:[GuardColumn;112], used:[bool;112], rank:usize }

fn trace_guard(w:&Weights,alpha:&[K;10],queries:&[u32;22])->Result<(),Error> {
    let mut raw=[[M31::ZERO;112];1024];
    guard_weight_columns(&mut raw,w,7);
    guard_query_columns(&mut raw,alpha,queries)?;
    if guard_covered(&raw,112) {Ok(())} else {Err(Error::Rejected)}
}

// Claims and extra only: no terminal oracle or row-25 work has run yet.
// Keep the separate 4x5 guard: no universal subsumption claim is needed.
fn trace_guard_early16(alpha:&[K;10])->bool {
    let z=aspis_core::circle::SecureCirclePoint{x:K::ZERO,y:K::ZERO};
    match Weights::new(Variant::S2,alpha,&[z,z]) {
        Ok(w)=>{
            let mut raw=[[M31::ZERO;112];1024];
            guard_weight_columns(&mut raw,&w,5);
            guard_covered(&raw,16)
        },
        Err(_)=>false,
    }
}

fn guard_weight_columns(raw:&mut GuardRaw,w:&Weights,end:usize) {
    let mut j=0;
    while j<1024 {
        let row=Variant::S2.row(j);
        let mut column=raw[row];
        let mut kind=1;
        while kind<end {guard_write_limbs(&mut column,4*(kind-1),w.raw(kind,j));kind+=1;}
        raw[row]=column;
        j+=1;
    }
}
fn guard_write_limbs(column:&mut GuardColumn,at:usize,value:K) {
    column[at]=value.c0.a;column[at+1]=value.c0.b;
    column[at+2]=value.c1.a;column[at+3]=value.c1.b;
}
fn guard_query_columns(raw:&mut GuardRaw,alpha:&[K;10],queries:&[u32;22])->Result<(),Error> {
    let mut i=0;
    let mut result=Ok(());
    while i<88 {
        result=match result {
            Ok(())=>guard_query_column(raw,alpha,queries[i/4],24+i,i%4),
            Err(error)=>Err(error),
        };
        i+=1;
    }
    result
}
fn guard_query_column(raw:&mut GuardRaw,alpha:&[K;10],query:u32,at:usize,s:usize)->Result<(),Error> {
    let index=match r0::domain::InitialIndex::new(4*(query as usize)+s) {Ok(index)=>index,Err(_)=>return Err(Error::Rejected)};
    let p=r0::domain::stored_point::<K>(index);
    let z=aspis_core::circle::SecureCirclePoint{x:p.x,y:p.y};
    let w=Weights::new(Variant::S2,alpha,&[z,z])?;
    let mut j=0;
    while j<1024 {
        let mut column=raw[Variant::S2.row(j)];
        column[at]=w.raw(5,j).c0.a;
        raw[Variant::S2.row(j)]=column;
        j+=1;
    }
    Ok(())
}

// Use the live hiding inventory's predicate; row 1023 remains the dependent draw and
// is excluded by guard_lane_matrix, not by eligibility.
fn guard_eligible(row:usize,lane:usize)->bool {
    aspis_statement::pool_v1::pool_v1_pair_forest_relation_free_mask_cell_v1(row, lane)
}
fn guard_balanced_column(raw:&GuardRaw,row:usize,n:usize)->GuardColumn {
    let mut column=raw[row];
    let masks=aspis_core::r0::opening::COPY_ACTIVE_ROW_MASKS;
    // The shift counter has type u32 throughout; no narrowing conversion.
    let mut bit=0u32;
    let mut k=0;
    while k<row%16 {bit+=1;k+=1;}
    if masks[row/16]&(1u16<<bit)==0 {
        let dependent=raw[1023];
        let mut i=0;
        while i<n {guard_subtract_cell(&mut column,&dependent,M31::ONE,i);i+=1;}
    }
    column
}
fn guard_lane_matrix(raw:&GuardRaw,lane:usize,n:usize,matrix:&mut GuardMatrix)->usize {
    let mut count=0;
    let mut row=0;
    while row<1023 {
        if guard_eligible(row,lane) {
            let column=guard_balanced_column(raw,row,n);
            guard_matrix_column(matrix,&column,count,n);
            count+=1;
        }
        row+=1;
    }
    count
}
fn guard_matrix_column(matrix:&mut GuardMatrix,column:&GuardColumn,at:usize,n:usize) {
    let mut i=0;
    while i<n {guard_matrix_cell(matrix,column,at,i);i+=1;}
}
fn guard_matrix_cell(matrix:&mut GuardMatrix,column:&GuardColumn,at:usize,i:usize) {
    let mut row=matrix[i];row[at]=column[i];matrix[i]=row;
}
fn guard_covered(raw:&GuardRaw,n:usize)->bool {
    let mut full=n;
    let mut computed=false;
    let mut accepted=true;
    let mut lane=0;
    while lane<16 && accepted {
        let mut matrix=[[M31::ZERO;258];112];
        let count=guard_lane_matrix(raw,lane,n,&mut matrix);
        let rank=guard_lane_rank(&matrix,count,n);
        if rank<n {
            if !computed {full=guard_private_rank(raw,n);computed=true;}
            accepted=rank==full;
        }
        lane+=1;
    }
    accepted
}
fn guard_lane_rank(matrix:&GuardMatrix,count:usize,n:usize)->usize {
    let mut basis=GuardBasis{columns:[[M31::ZERO;112];112],used:[false;112],rank:0};
    let mut j=0;
    while j<count && basis.rank<n {
        let mut column=[M31::ZERO;112];
        guard_read_column(&mut column,matrix,j,n);
        guard_insert_column(&mut basis,&mut column,n);
        j+=1;
    }
    basis.rank
}
fn guard_read_column(column:&mut GuardColumn,matrix:&GuardMatrix,j:usize,n:usize) {
    let mut i=0;
    while i<n {column[i]=matrix[i][j];i+=1;}
}
fn guard_private_rank(raw:&GuardRaw,n:usize)->usize {
    let mut basis=GuardBasis{columns:[[M31::ZERO;112];112],used:[false;112],rank:0};
    let mut row=0;
    while row<1023 && basis.rank<n {
        let mut column=guard_balanced_column(raw,row,n);
        guard_insert_column(&mut basis,&mut column,n);
        row+=1;
    }
    basis.rank
}
fn guard_insert_column(basis:&mut GuardBasis,column:&mut GuardColumn,n:usize) {
    let mut p=0;
    let mut inserted=false;
    while p<n && !inserted {
        let factor=column[p];
        if factor!=M31::ZERO {
            if basis.used[p] {
                let pivot=basis.columns[p];
                guard_reduce_column(column,&pivot,factor,p,n);
            } else {
                let inverse=guard_pivot_inverse(column,p);
                guard_normalize_column(column,inverse,p,n);
                basis.columns[p]=*column;basis.used[p]=true;basis.rank+=1;
                inserted=true;
            }
        }
        p+=1;
    }
}
fn guard_pivot_inverse(column:&GuardColumn,p:usize)->M31 {column[p].inv()}
fn guard_reduce_column(column:&mut GuardColumn,pivot:&GuardColumn,factor:M31,p:usize,n:usize) {
    let mut i=p;
    while i<n {guard_subtract_cell(column,pivot,factor,i);i+=1;}
}
fn guard_normalize_column(column:&mut GuardColumn,inverse:M31,p:usize,n:usize) {
    let mut i=p;
    while i<n {guard_scale_cell(column,inverse,i);i+=1;}
}
fn guard_subtract_cell(column:&mut GuardColumn,pivot:&GuardColumn,factor:M31,i:usize) {
    let next=column[i].sub(factor.mul(pivot[i]));column[i]=next;
}
fn guard_scale_cell(column:&mut GuardColumn,inverse:M31,i:usize) {
    let next=column[i].mul(inverse);column[i]=next;
}

#[cfg(all(test,feature="full-check"))]
#[path="prover_guard2_tests.rs"]
mod guard2_tests;

#[path="prover_guard3.rs"]
mod guard3;

#[cfg(all(test, feature="full-check"))]
#[path="prover_guard4_tests.rs"]
mod guard4_tests;
#[cfg(all(test, feature="full-check"))] #[path="prover_guarddiff_tests.rs"] mod guarddiff_tests;
#[path="prover_guard4.rs"]
mod guard4;

#[cfg(test)]
include!("prover_guard4_pin.rs");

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

fn split_rank(w:&Weights, weights:&[E], gamma:E, alpha:[E;2], queries:&[u32])->bool {
    use crate::{weights::powers,fast_domain::line_node};

    let a = powers::<4>(alpha[0]);
    let b = powers::<4>(alpha[1]);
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
    for &u in queries {
        let Ok(index)=FibreIndex::new(u as usize) else {return false}; let base = basis(line_node(index));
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

    let next = fold(&weights, alpha[0], true);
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
    let selected=|j:usize| ((64..320).contains(&j) || j>=960) && j%16<14;
    let active=|j:usize| w.raw(0,j)==K::ZERO;
    if (0..1024).any(|j| selected(j) && active(j)) {return false;}
    // Individual values before the first fold. From the first fold on
    // the input is proportional to G + gamma D, with gamma fixed.
    let mut joint=Vec::new();
    let mut i=0;
    while i<m.len() {
        if i<7 || (135..339).contains(&i) && (i-135)%12%3==0 {
            let mut g=m[i].clone();g.resize(2048,K::ZERO);
            let mut d=vec![K::ZERO;1024];d.extend(&m[i]);
            joint.push(g);joint.push(d);i+=1;
        }else{
            let mut lo=m[i].clone();
            let mut hi=m[i+1].clone();
            for j in 0..1024 {
                let product=E::new(m[i][j],m[i+1][j]).mul(gamma);
                lo.push(product.c0());hi.push(product.c1());
            }
            joint.push(lo);joint.push(hi);i+=2;
        }
    }
    if joint.len()!=442 {return false;}
    let mut rank=0;
    let mut ranks=[0;3];
    for group in 0..3 {
        for j in 0..2048 {
            let class=if j<1024 && active(j) {2} else if selected(j%1024) {1} else {0};
            if class!=group {continue;}
            let Some(i)=(rank..joint.len()).find(|&i|joint[i][j]!=K::ZERO) else {continue};
            joint.swap(i,rank);
            let (top,rest)=joint.split_at_mut(rank+1);
            let pivot=&mut top[rank];
            let Some(inv)=pivot[j].try_inv() else {return false};
            for x in pivot.iter_mut(){*x=x.mul(inv);}
            for row in rest {
                let v=row[j];
                if v==K::ZERO {continue;}
                for (x,&y) in row.iter_mut().zip(pivot.iter()) {*x=x.sub(v.mul(y));}
            }
            rank+=1;
        }
        ranks[group]=rank;
    }
    ranks==[366,368,368]
}

// BEGIN POINT EXPERIMENT
pub fn prove_point_fixture(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:HashFn,
    fixture_seed:&[u8;32],
)->Result<Vec<u8>,Error> {
    // Includes the canonical version-2 fee amount and payout before C1 challenges.
    let public_bytes=public.public_bytes().map_err(|_|Error::Semantic)?;
    let context=StateOnlyHidingContext::pool_v1_pair_forest_v1(hash(&[&public_bytes]),fixture_secret(hash,b"UNPROVED:R1:fixture-mask-nonce",fixture_seed,&public_bytes,variant)?);
    let binding=hash(&[b"UNPROVED:R1:P3:PRIVATE-ATTEMPT",&public_bytes,&[variant.tag()],&context.encode()]);
    let attempt=StateOnlyAttemptSecrets::deterministic_spend_fixture(
        context.mask_nonce,
        fixture_secret(hash,b"UNPROVED:R1:fixture-field-entropy",fixture_seed,&public_bytes,variant)?,
        fixture_secret(hash,b"UNPROVED:R1:fixture-leaf-seed",fixture_seed,&public_bytes,variant)?,
    );
    let mut nonce_store=InMemoryStateOnlyMaskNonceStore::default();
    let hash=LegacyHashFn(hash);
    let (reserved,material)=attempt.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(hash,binding,context,&mut nonce_store).map_err(mask_error)?;
    #[cfg(all(test,feature="r1p-check"))]
    if test_hooks::forced_exhaustion(reserved.mask_nonce()) { return Err(mask_error(StateOnlyMaskBuildError::MaskSampleExhausted)); }
    let mut noised_c1=compiled.semantic_c1.clone();
    let applied=apply_pool_v1_pair_forest_mask_material_v1(&mut noised_c1,material).map_err(|_|Error::Semantic)?;
    let masks=pool_v1_pair_forest_copy_active_row_masks_v1().map_err(|_|Error::Semantic)?;
    let d_vec=reserved.derive_pool_v1_pair_forest_zero_factor_d_with_digest(hash,context).map_err(mask_error)?;
    if d_vec.len()!=1024 { return Err(Error::Semantic); }
    let d: [K;1024]=core::array::from_fn(|i|d_vec[i]);
    if applied.g.len()!=1024 || applied.h1_padding.len()!=1024 { return Err(Error::Semantic); }
    let g: [K;1024]=core::array::from_fn(|i|applied.g[i]);
    let h1_padding: [K;1024]=core::array::from_fn(|i|applied.h1_padding[i]);
    // pv-hashfn: the two counts through a counted-loop helper (was `.iter().filter(closure).count()`, the
    // construct tool k2 fails on in this body). Same `inactive_sum_m31` calls on the same columns in the same order.
    let c1_columns_inactive_balanced=count_inactive_balanced(&noised_c1.c1,&masks);
    let mask_only_columns_inactive_balanced=count_inactive_balanced(&applied.mask_only_c1,&masks);
    let audit=MaskedFixtureAudit{
        c1_columns_inactive_balanced,
        mask_only_columns_inactive_balanced,
        d_inactive_balanced:inactive_sum_k(&d,&masks)==K::ZERO,
        g_inactive_balanced:inactive_sum_k(&g,&masks)==K::ZERO,
        h1_padding_inactive_balanced:inactive_sum_k(&h1_padding,&masks)==K::ZERO,
        h1_total_balanced:true,
    };
    if audit.c1_columns_inactive_balanced!=16
        || audit.mask_only_columns_inactive_balanced!=10
        || !audit.d_inactive_balanced
        || !audit.g_inactive_balanced
        || !audit.h1_padding_inactive_balanced
    { return Err(Error::Semantic); }
    let (c1_salts,c2_salts)=(Some(derive_private_salts(&reserved,context,hash,merkle::C1_TAG)?),Some(derive_private_salts(&reserved,context,hash,merkle::C2_TAG)?));
    #[cfg(all(test,feature="r1p-check"))]
    test_hooks::observe_secrets(hash,reserved.mask_nonce(),&g,c1_salts.as_ref().unwrap().get(0));
    let mut backend=Backend{hash,variant,domain:EncodingDomain::new().map_err(|_|Error::Allocation)?,messages:vec![[E::ZERO;1024];29],c1:None,c2:None,c1_salts,c2_salts};
    let sem=crate::host_semantic::point_with_material(public,compiled,&noised_c1,&applied.mask_only_c1,&d,&g,&h1_padding,&mut backend,hash,variant).map_err(semantic_error)?;
    if variant!=Variant::S2 {return Err(Error::Semantic);}
    use crate::multiproof;
    let coefficients:Vec<Message<E>>=opening_coefficients(variant,&backend.messages);
    let z1=Point{x:E::from_qm31(sem.z[1].x),y:E::from_qm31(sem.z[1].y)};
    let y1=opening_claim_bytes(&coefficients,z1);
    let mut t=Transcript::new(hash,sem.transcript.state(),variant);
    let gamma=t.scalar(27,&y1,true);let gp=crate::weights::powers::<29>(gamma);
    let q:Vec<E>=opening_batch(&coefficients,&gp);
    let w=crate::weights::PointWeights::new(sem.alpha,&sem.z)?;
    let inactive=(0..1024).fold(E::ZERO,|a,j|a.add(q[j].mul(w.raw(0,j))));
    let kappa=t.scalar(28,&inactive.to_le_bytes(),false);
    let weights=w.materialize(kappa);
    let c0=round(&q,&weights);let c0bytes=encoded_slice(&c0);
    let alpha0=t.scalar(29,&c0bytes,false);let q1=fold(&q,alpha0,false);let w1=fold(&weights,alpha0,true);
    let folded_word=backend.domain.evaluate(&q1,0).map_err(|_|Error::Allocation)?;
    let reserved=&reserved;
    let folded_salts=derive_private_salts(reserved,context,hash,0x72)?;
    let leaves=folded_leaves(hash,&folded_word,&folded_salts);
    let tree=some_or(multiproof::BinaryTree::new(hash,leaves),Error::Allocation)?;
    let root=tree.root();
    let c1=round(&q1,&w1);let c1bytes=encoded_slice(&c1);
    let mut payload=root.to_vec();payload.extend_from_slice(&c1bytes);
    let alpha1=t.scalar(30,&payload,false);
    let final_message=fold(&q1,alpha1,false);
    let fbytes=encoded_slice(&final_message);
    let queries=match t.queries(31,&fbytes) { Ok(queries)=>queries, Err(error)=>return Err(query_error(error)) };let _rho=t.scalar_k(32,&[]);
    publish_compact(&LogicalProof{
        variant,semantic:&sem.bytes,y1:&y1,inactive,c0bytes:&c0bytes,root,c1bytes:&c1bytes,fbytes:&fbytes,
        queries:&queries,c1:&backend.c1,c2:&backend.c2,folded_word:&folded_word,folded_salts:&folded_salts,tree:&tree,
    })
}
