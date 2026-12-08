import R2LMaterialSeedPrograms

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def dSeedPrefix {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : ReservedStateOnlyAttemptSecrets) (hash : H)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (expected : U64) :
    Result (core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError) := do
  let checked ← ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context
  tryValue checked fun _ =>
    if context.layout_factor_fingerprint != expected then ok (.Err .Layout)
    else do
      let binding ← pool_v1_private_attempt_binding_with_digest dg hash self.precommit_binding context
      let seed ← zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        self.source_mask_seed
      let bytes ← dg.digest hash (dSeedParts binding seed)
      ok (.Ok bytes)

/-- The exact remaining D computation. The expander, sampling, balancing,
mem.take and every outer/Rust failure remain after the seed cut. -/
def dAfterSeed {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (masks : Array U16 64#usize) (bytes : Array U8 32#usize) :
    Result (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) StateOnlyMaskBuildError) := do
  let expander ← Profile21SourceExpander.new dg hash bytes
  let values := alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize
  let (sampledResult, _, sampled) ← sampleValues dg 1024 expander values
  tryValue sampledResult fun _ => do
    let active ← expandActive masks 1024 (Array.repeat 1024#usize false) 0#usize 0#u32
    let dependent ← firstInactive active 1024 1024#usize 0#usize
    if dependent = 1024#usize then ok (.Err .Layout) else do
      let sum ← inactiveSum (alloc.vec.Vec.deref sampled) active dependent 1024 aspis_core.field.QM31.ZERO 0#usize
      let replacement ← aspis_core.field.QM31.sub aspis_core.field.QM31.ZERO sum
      let (_, writeBack) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) sampled dependent
      let updated := writeBack replacement
      let (result, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) updated
      ok (.Ok result)

/-- Factoring the seed leaves every failed branch intact; no oracle or
allocation interpretation is required for this source equation. -/
theorem zero_factor_d_seed_cut {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : ReservedStateOnlyAttemptSecrets) (hash : H)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (expected : U64)
    (masks : Array U16 64#usize) :
    zeroFactorD dg self hash context expected masks = (do
      let seed ← dSeedPrefix dg self hash context expected
      tryValue seed (dAfterSeed dg hash masks)) := by
  unfold zeroFactorD dSeedPrefix
  simp only [tryValue_match,bind_tc_eq,Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind (ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context))
  funext checked
  cases checked with
  | Err error => simp only [bind_ok,tryValue_match]
  | Ok unit =>
    dsimp only
    split
    · simp only [bind_ok,tryValue_match]
    · simp only [bind_tc_eq,Std.bind_assoc]
      apply congrArg (Aeneas.Std.bind
        (pool_v1_private_attempt_binding_with_digest dg hash self.precommit_binding context))
      funext binding
      apply congrArg (Aeneas.Std.bind (zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        self.source_mask_seed))
      funext seed
      simp only [dSeedParts,bind_tc_eq,Std.bind_assoc,bind_ok,tryValue_match,dAfterSeed]

/-- The actual generic emitted D declaration at the same cut. -/
theorem derive_d_seed_cut {H : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (self : ReservedStateOnlyAttemptSecrets) (hash : H)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (expected : U64)
    (masks : Array U16 64#usize) :
    ReservedStateOnlyAttemptSecrets.derive_pool_v1_zero_factor_d dg self hash context expected masks = (do
      let seed ← dSeedPrefix dg self hash context expected
      tryValue seed (dAfterSeed dg hash masks)) := by
  rw [derive_d platform,zero_factor_d_seed_cut]

def dSeedProgram {A : Type} (self : ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (expected : U64)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  nativeStep (ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context) fun checked =>
    match checked with
    | .Err error => next (.Err error)
    | .Ok _ => if context.layout_factor_fingerprint != expected then next (.Err .Layout)
      else privateBindingProgram self.precommit_binding context fun binding =>
        nativeStep (zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
          (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          self.source_mask_seed) fun seed =>
        .ask (digestAddress (dSeedParts binding seed)) fun answer => next (.Ok (sourceState answer))

/-- Arbitrary adaptive continuation, including failure or divergence after the
D-seed read. No hashing computation is hidden in an oracle-free step. -/
theorem d_seed_source_program {A : Type} (oracle : Hash) (self : ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (expected : U64)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (dSeedPrefix oracleDigest self oracle context expected)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (dSeedProgram self context expected next)).2 := by
  simp only [dSeedPrefix,dSeedProgram,native_step_eval,tryValue_match,bind_tc_eq,Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind (ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context))
  funext checked
  cases checked with
  | Err error => simp only [bind_ok]
  | Ok unit =>
    dsimp only
    split
    · simp only [bind_ok]
    · simp only [private_binding,privateBindingParts,privateBindingProgram,native_step_eval,dSeedParts,oracleDigest,
        bind_tc_eq,Std.bind_assoc,bind_ok,eval]

#print axioms zero_factor_d_seed_cut
#print axioms derive_d_seed_cut
#print axioms d_seed_source_program
end PTOP.R2L.Material
end
