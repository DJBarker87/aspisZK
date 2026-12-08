import R2LEffectsGmExpanderFrames
import R2LEffectsBindingFrames
import R2LMaterialDeriveD

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_entropy aspis_prover.state_only_hiding
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Bounded ASCII domain literal for zero-factor D seed. -/
theorem d_seed_ascii :
    "aspis:state-only:pool-v1:zero-factor-d-seed:v1".toUTF8.toList =
      ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,122,101,114,111,45,102,97,99,116,111,114,45,100,45,115,101,101,100,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:pool-v1:zero-factor-d-seed:v1".toUTF8.size = 46 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem d_seed_domain_bytes :
    POOL_V1_D_SEED_DOMAIN.val.map sourceByte = ascii "aspis:state-only:pool-v1:zero-factor-d-seed:v1" := by
  simp only [POOL_V1_D_SEED_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,d_seed_ascii]
  decide

def dSeedParts (binding : Array U8 32#usize) (seed : Slice U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [POOL_V1_D_SEED_DOMAIN, Array.to_slice binding, seed])

/-- Exact three-part model address for ExtraFrame.dSeed. -/
theorem source_d_seed_address (attemptBinding seed : State) :
    digestAddress (dSeedParts (sourceState attemptBinding) (Array.to_slice (sourceState seed))) =
      (ExtraFrame.dSeed attemptBinding seed).address := by
  simp only [digestAddress,dSeedParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    d_seed_domain_bytes,ExtraFrame.address,List.append_assoc]

/-- Complete Program for sampling one QM31 from Profile21SourceExpander. -/
def sourceQM31Program {A : Type} (self : Profile21SourceExpander Hash)
    (next : (core.result.Result aspis_core.field.QM31 StateOnlyMaskBuildError) × Profile21SourceExpander Hash →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  rejectSourceProgram 16 self fun p1 =>
    match p1.1 with
    | .Err e => next (.Err e, p1.2)
    | .Ok a => rejectSourceProgram 16 p1.2 fun p2 =>
      match p2.1 with
      | .Err e => next (.Err e, p2.2)
      | .Ok b => rejectSourceProgram 16 p2.2 fun p3 =>
        match p3.1 with
        | .Err e => next (.Err e, p3.2)
        | .Ok c => rejectSourceProgram 16 p3.2 fun p4 =>
          match p4.1 with
          | .Err e => next (.Err e, p4.2)
          | .Ok d => next (.Ok {c0 := {a := a, b := b}, c1 := {a := c, b := d}}, p4.2)

theorem source_qm31_hash {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : Profile21SourceExpander H) out
    (returned : Material.sampleQM31 dg self = ok out) :
    out.2.hash = self.hash := by
  unfold Material.sampleQM31 at returned
  rw [Material.sampleThen_match] at returned
  obtain ⟨⟨r1,s1⟩,h1,returned⟩ := I1.bind_returns _ _ _ returned
  have hs1 := source_rejection_hash dg 16 self (r1,s1) h1
  simp only [uncurry_apply_pair] at returned
  cases r1 with
  | Err e =>
    cases Result.ok_injective returned
    exact hs1
  | Ok a =>
    dsimp only at returned
    rw [Material.sampleThen_match] at returned
    obtain ⟨⟨r2,s2⟩,h2,returned⟩ := I1.bind_returns _ _ _ returned
    have hs2 := (source_rejection_hash dg 16 s1 (r2,s2) h2).trans hs1
    simp only [uncurry_apply_pair] at returned
    cases r2 with
    | Err e =>
      cases Result.ok_injective returned
      exact hs2
    | Ok b =>
      dsimp only at returned
      rw [Material.sampleThen_match] at returned
      obtain ⟨⟨r3,s3⟩,h3,returned⟩ := I1.bind_returns _ _ _ returned
      have hs3 := (source_rejection_hash dg 16 s2 (r3,s3) h3).trans hs2
      simp only [uncurry_apply_pair] at returned
      cases r3 with
      | Err e =>
        cases Result.ok_injective returned
        exact hs3
      | Ok c =>
        dsimp only at returned
        rw [Material.sampleThen_match] at returned
        obtain ⟨⟨r4,s4⟩,h4,returned⟩ := I1.bind_returns _ _ _ returned
        have hs4 := (source_rejection_hash dg 16 s3 (r4,s4) h4).trans hs3
        simp only [uncurry_apply_pair] at returned
        cases r4 with
        | Err e =>
          cases Result.ok_injective returned
          exact hs4
        | Ok d =>
          cases Result.ok_injective returned
          exact hs4

theorem source_qm31_source_program {A : Type} (oracle : Hash)
    (self : Profile21SourceExpander Hash) (sameOracle : self.hash = oracle)
    (next : (core.result.Result aspis_core.field.QM31 StateOnlyMaskBuildError) × Profile21SourceExpander Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (Material.sampleQM31 oracleDigest self)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (sourceQM31Program self next)).2 := by
  unfold Material.sampleQM31 sourceQM31Program
  rw [Material.sampleThen_match]
  simp only [bind_tc_eq, Std.bind_assoc]
  rw [← source_rejection_source_program oracle 16 self sameOracle]
  apply effect_bind_returned_congr
  rintro ⟨r1,s1⟩ h1
  have hs1 : s1.hash = oracle := (source_rejection_hash oracleDigest 16 self (r1,s1) h1).trans sameOracle
  simp only [uncurry_apply_pair]
  cases r1 with
  | Err e => simp only [bind_ok]
  | Ok a =>
    dsimp only
    rw [Material.sampleThen_match]
    simp only [bind_tc_eq, Std.bind_assoc]
    rw [← source_rejection_source_program oracle 16 s1 hs1]
    apply effect_bind_returned_congr
    rintro ⟨r2,s2⟩ h2
    have hs2 : s2.hash = oracle := (source_rejection_hash oracleDigest 16 s1 (r2,s2) h2).trans hs1
    simp only [uncurry_apply_pair]
    cases r2 with
    | Err e => simp only [bind_ok]
    | Ok b =>
      dsimp only
      rw [Material.sampleThen_match]
      simp only [bind_tc_eq, Std.bind_assoc]
      rw [← source_rejection_source_program oracle 16 s2 hs2]
      apply effect_bind_returned_congr
      rintro ⟨r3,s3⟩ h3
      have hs3 : s3.hash = oracle := (source_rejection_hash oracleDigest 16 s2 (r3,s3) h3).trans hs2
      simp only [uncurry_apply_pair]
      cases r3 with
      | Err e => simp only [bind_ok]
      | Ok c =>
        dsimp only
        rw [Material.sampleThen_match]
        simp only [bind_tc_eq, Std.bind_assoc]
        rw [← source_rejection_source_program oracle 16 s3 hs3]
        apply effect_bind_returned_congr
        rintro ⟨r4,s4⟩ h4
        simp only [uncurry_apply_pair]
        cases r4 with
        | Err e => simp only [bind_ok]
        | Ok d => simp only [bind_ok]

/-- Complete Program for sampling n QM31 values into a vector. -/
def sampleValuesProgram {A : Type} : Nat → Profile21SourceExpander Hash →
    alloc.vec.Vec aspis_core.field.QM31 →
    ((core.result.Result Unit StateOnlyMaskBuildError) × Profile21SourceExpander Hash ×
      alloc.vec.Vec aspis_core.field.QM31 → Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, self, values, next => next (.Ok (), self, values)
  | n+1, self, values, next =>
    sourceQM31Program self fun pair =>
      match pair.1 with
      | .Err e => next (.Err e, pair.2, values)
      | .Ok value =>
        resultProgram (alloc.vec.Vec.push values value) fun appended =>
          sampleValuesProgram n pair.2 appended next

theorem sample_values_source_program {A : Type} (oracle : Hash) (n : Nat) :
    ∀ (self : Profile21SourceExpander Hash), self.hash = oracle →
    ∀ (values : alloc.vec.Vec aspis_core.field.QM31)
      (next : (core.result.Result Unit StateOnlyMaskBuildError) × Profile21SourceExpander Hash ×
        alloc.vec.Vec aspis_core.field.QM31 → Program Bytes State (Result A)),
    Aeneas.Std.bind (Material.sampleValues oracleDigest n self values)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (sampleValuesProgram n self values next)).2 := by
  induction n with
  | zero => intros; simp only [Material.sampleValues, sampleValuesProgram, bind_ok]
  | succ n ih =>
    intro self sameOracle values next
    simp only [Material.sampleValues, sampleValuesProgram, bind_tc_eq, Std.bind_assoc]
    rw [← source_qm31_source_program oracle self sameOracle]
    apply effect_bind_returned_congr
    rintro ⟨r,st⟩ hr
    have hst : st.hash = oracle := (source_qm31_hash oracleDigest self (r,st) hr).trans sameOracle
    simp only [uncurry_apply_pair]
    cases r with
    | Err e => simp only [bind_ok]
    | Ok value =>
      simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
      apply effect_bind_congr
      intro appended
      exact ih st hst appended next

/-- Pure post-sampling D balancing step (zero oracle calls). -/
def balanceZeroFactorD (masks : Array U16 64#usize)
    (sampled : alloc.vec.Vec aspis_core.field.QM31) :
    Result (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) := do
  let active ← Material.expandActive masks 1024 (Array.repeat 1024#usize false) 0#usize 0#u32
  let dependent ← Material.firstInactive active 1024 1024#usize 0#usize
  if dependent = 1024#usize then ok (.Err .Layout) else do
    let sum ← Material.inactiveSum (alloc.vec.Vec.deref sampled) active dependent 1024
      aspis_core.field.QM31.ZERO 0#usize
    let replacement ← aspis_core.field.QM31.sub aspis_core.field.QM31.ZERO sum
    let (_, writeBack) ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) sampled dependent
    let updated := writeBack replacement
    let (result, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) updated
    ok (.Ok result)

/-- Complete Program for derive_pool_v1_zero_factor_d, preserving context validation,
fingerprint check, repeated attemptBinding, dSeed, Profile21SourceExpander.new,
all 1024 QM31 rejection-sampled draws, and the pure balance step. -/
def zeroFactorDProgram {A : Type} (hash : Hash)
    (self : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (expected : U64) (masks : Array U16 64#usize)
    (next : core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  resultProgram (ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context) fun r =>
    match r with
    | .Err e => next (.Err e)
    | .Ok _ =>
      if context.layout_factor_fingerprint != expected then
        next (.Err .Layout)
      else
        privateBindingProgram self.precommit_binding context fun binding =>
          resultProgram (zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
            (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
            self.source_mask_seed) fun seed =>
            .ask (digestAddress (dSeedParts binding seed)) fun dseed =>
              resultProgram (Profile21SourceExpander.new oracleDigest hash (sourceState dseed)) fun expander =>
                sampleValuesProgram 1024 expander
                  (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) fun sres =>
                  match sres.1 with
                  | .Err e => next (.Err e)
                  | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) next

/-- Exact source equation for derive_pool_v1_zero_factor_d under oracleDigest. -/
theorem zero_factor_d_source_program {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (self : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext) (expected : U64) (masks : Array U16 64#usize)
    (next : core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (ReservedStateOnlyAttemptSecrets.derive_pool_v1_zero_factor_d
        oracleDigest self oracle context expected masks)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (zeroFactorDProgram oracle self context expected masks next)).2 := by
  rw [Material.derive_d platform]
  unfold Material.zeroFactorD zeroFactorDProgram
  simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
  apply effect_bind_congr
  intro checked
  rw [Material.tryValue_match]
  cases checked with
  | Err e => simp only [bind_ok]
  | Ok u =>
    by_cases hfp : (context.layout_factor_fingerprint != expected) = true
    · simp only [hfp, ite_true, bind_ok]
    · simp only [hfp, Bool.false_eq_true, ite_false, bind_tc_eq, Std.bind_assoc]
      rw [← private_binding_source_program oracle self.precommit_binding context]
      apply effect_bind_congr
      intro binding
      simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
      apply effect_bind_congr
      intro seed
      simp only [oracleDigest, bind_ok, eval, dSeedParts, result_program_eval, bind_tc_eq, Std.bind_assoc]
      apply effect_bind_returned_congr
      intro expander hexp
      have hhash : expander.hash = oracle := by
        rw [Material.expander_new] at hexp
        obtain ⟨z, _, hexp⟩ := I1.bind_returns _ _ _ hexp
        cases Result.ok_injective hexp
        rfl
      rw [← sample_values_source_program oracle 1024 expander hhash]
      apply effect_bind_congr
      rintro ⟨r1, st, sampled⟩
      simp only [uncurry_apply_pair]
      rw [Material.tryValue_match]
      cases r1 with
      | Err e => simp only [bind_ok]
      | Ok _ =>
        simp only [balanceZeroFactorD, result_program_eval]

/-- Exact model prefix of zeroFactorDProgram when validation, fingerprint, and
Zeroizing as_ref succeed: asks ExtraFrame.attemptBinding then ExtraFrame.dSeed
before running the 1024-element source-expander sampling program. -/
theorem zero_factor_d_model_prefix {A : Type} (hash : Hash)
    (self : ReservedStateOnlyAttemptSecrets) (precommit statement nonce seed : State)
    (expected : U64) (masks : Array U16 64#usize)
    (valid : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self
      (timedSourceContext (sourceState statement) (sourceState nonce)) = ok (.Ok ()))
    (fpEq : (timedSourceContext (sourceState statement) (sourceState nonce)).layout_factor_fingerprint = expected)
    (precommitEq : self.precommit_binding = sourceState precommit)
    (seedEq : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.source_mask_seed = ok (Array.to_slice (sourceState seed)))
    (next : core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    zeroFactorDProgram hash self (timedSourceContext (sourceState statement) (sourceState nonce))
        expected masks next =
      .ask (ExtraFrame.attemptBinding precommit statement nonce).address fun ab =>
        .ask (ExtraFrame.dSeed ab seed).address fun dseed =>
          resultProgram (Profile21SourceExpander.new oracleDigest hash (sourceState dseed)) fun expander =>
            sampleValuesProgram 1024 expander
              (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) fun sres =>
              match sres.1 with
              | .Err e => next (.Err e)
              | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) next := by
  have hneq : ((timedSourceContext (sourceState statement) (sourceState nonce)).layout_factor_fingerprint != expected) = false := by
    simp [fpEq]
  simp only [zeroFactorDProgram, valid, result_program_ok, hneq, Bool.false_eq_true, ite_false,
    precommitEq, private_binding_model_program, seedEq]
  congr 1
  funext ab
  rw [source_d_seed_address]

#print axioms source_d_seed_address
#print axioms source_qm31_source_program
#print axioms sample_values_source_program
#print axioms zero_factor_d_source_program
#print axioms zero_factor_d_model_prefix
end PTOP.R2L.Gm
end
