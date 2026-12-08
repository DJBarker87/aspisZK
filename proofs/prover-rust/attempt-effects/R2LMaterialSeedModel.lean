import R2LMaterialDSeedCut
import R2LMaterialReservedOrigin

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude AspisRR.Fixed
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Successful construction/readback contents only. This is a DRAFT explicit
library interpretation row, not allocation or source-program returningness. -/
def ZeroizingNewAsRef32 : Prop :=
  ∀ (bytes : Array U8 32#usize) (wrapped : zeroize.Zeroizing (Array U8 32#usize)),
    zeroize.Zeroizing.new
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      bytes = ok wrapped →
    zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      wrapped = ok (Array.to_slice bytes)

/-- Actual reserved source-seed construction identifies the model seed value.
The source seed is not chosen to make the model equation hold. -/
theorem reserved_source_seed_model
    (row : ZeroizingNewAsRef32) (oracle : Hash) (attempt : StateOnlyAttemptSecrets)
    (binding statement nonce root : State)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (origin : ReservedSeedOrigin oracleDigest attempt oracle (sourceState binding) context reserved)
    (encoded : Array U8 81#usize)
    (encoding : aspis_core.state_only_hiding.StateOnlyHidingContext.encode context = ok encoded)
    (contextBytesEq : encoded.val.map sourceByte = contextBytes statement nonce)
    (rootAccess : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (Array.to_slice (sourceState root))) :
    zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.source_mask_seed = ok (Array.to_slice (sourceState
        (answer oracle (.sourceSeed binding statement nonce root)))) := by
  obtain ⟨_,_,_,_,enc,entropy,bytes,erased,he,hr,hb,hn,_⟩ := origin
  have encEq : enc = encoded := Result.ok_injective (he.symm.trans encoding)
  have rootEq : entropy = Array.to_slice (sourceState root) :=
    Result.ok_injective (hr.symm.trans rootAccess)
  subst enc
  subst entropy
  have bytesEq : bytes = sourceState (answer oracle (.sourceSeed binding statement nonce root)) := by
    simpa only [oracleDigest,source_seed_model_address binding statement nonce root encoded contextBytesEq,
      answer] using (Result.ok_injective hb).symm
  rw [bytesEq] at hn
  exact row _ _ hn

/-- The inherited salt seed is exactly the attempt's seed, at every getter
outcome; no successful zeroizing access is presumed by this transport. -/
theorem reserved_salt_seed_origin {H : Type} (dg : aspis_core.digest.Digest32 H)
    (attempt : StateOnlyAttemptSecrets) (hash : H) (binding : Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (origin : ReservedSeedOrigin dg attempt hash binding context reserved) :
    zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed =
    zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.leaf_salt_seed := by
  rw [origin.2.2.2.1]

/-- Model private-binding and salt addresses in their executed order. Each
invocation contributes both occurrences, even if they duplicate earlier asks. -/
theorem leaf_salt_model_program {A : Type} (self : ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (binding statement nonce seed : State) (tag : U8) (index : U32)
    (encoded : Array U8 81#usize)
    (sameBinding : self.precommit_binding = sourceState binding)
    (sameNonce : self.mask_nonce = sourceState nonce)
    (validated : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context = ok (.Ok ()))
    (encoding : aspis_core.state_only_hiding.StateOnlyHidingContext.encode context = ok encoded)
    (contextBytesEq : encoded.val.map sourceByte = contextBytes statement nonce)
    (seedAccess : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.leaf_salt_seed = ok (Array.to_slice (sourceState seed)))
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    leafSaltProgram self context tag index next =
      .ask (ExtraFrame.attemptBinding binding statement nonce).address fun b =>
        .ask (ExtraFrame.salt b nonce (sourceByte tag) index.val seed).address fun s =>
          next (.Ok (sourceState s)) := by
  rw [leaf_salt_two_reads self context tag index encoded (Array.to_slice (sourceState seed))
    validated encoding seedAccess]
  simp only [sameBinding,sameNonce,private_binding_model_address binding statement nonce encoded contextBytesEq,
    leaf_salt_model_address]

/-- The occurrence list keeps both asks and the entire arbitrary suffix. -/
theorem leaf_salt_model_trace {A : Type} (oracle : Hash) (self : ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (binding statement nonce seed : State) (tag : U8) (index : U32)
    (encoded : Array U8 81#usize)
    (sameBinding : self.precommit_binding = sourceState binding)
    (sameNonce : self.mask_nonce = sourceState nonce)
    (validated : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context = ok (.Ok ()))
    (encoding : aspis_core.state_only_hiding.StateOnlyHidingContext.encode context = ok encoded)
    (contextBytesEq : encoded.val.map sourceByte = contextBytes statement nonce)
    (seedAccess : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.leaf_salt_seed = ok (Array.to_slice (sourceState seed)))
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    let bf := (ExtraFrame.attemptBinding binding statement nonce).address
    let sf := (ExtraFrame.salt (oracle bf) nonce (sourceByte tag) index.val seed).address
    let tail := eval oracle (next (.Ok (sourceState (oracle sf))))
    eval oracle (leafSaltProgram self context tag index next) =
      ((bf,oracle bf)::(sf,oracle sf)::tail.1,tail.2) := by
  rw [leaf_salt_model_program self context binding statement nonce seed tag index encoded
    sameBinding sameNonce validated encoding contextBytesEq seedAccess]
  rfl

/-- D seed uses the distinct source seed and repeats the private-binding read.
Failed validation/fingerprint or native getter outcomes remain in dSeedProgram;
these hypotheses select precisely its two-ask case. -/
theorem d_seed_model_program {A : Type} (self : ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (expected : U64)
    (binding statement nonce seed : State) (encoded : Array U8 81#usize)
    (sameBinding : self.precommit_binding = sourceState binding)
    (validated : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context = ok (.Ok ()))
    (factor : context.layout_factor_fingerprint = expected)
    (encoding : aspis_core.state_only_hiding.StateOnlyHidingContext.encode context = ok encoded)
    (contextBytesEq : encoded.val.map sourceByte = contextBytes statement nonce)
    (seedAccess : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.source_mask_seed = ok (Array.to_slice (sourceState seed)))
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    dSeedProgram self context expected next =
      .ask (ExtraFrame.attemptBinding binding statement nonce).address fun b =>
        .ask (ExtraFrame.dSeed b seed).address fun s => next (.Ok (sourceState s)) := by
  have sameFactor : (context.layout_factor_fingerprint != expected) = false := by simp [factor]
  simp only [dSeedProgram,validated,native_step_ok,sameFactor,Bool.false_eq_true,ite_false,
    privateBindingProgram,encoding,seedAccess,sameBinding,
    private_binding_model_address binding statement nonce encoded contextBytesEq,d_seed_model_address]

#print axioms reserved_source_seed_model
#print axioms reserved_salt_seed_origin
#print axioms leaf_salt_model_program
#print axioms leaf_salt_model_trace
#print axioms d_seed_model_program
end PTOP.R2L.Material
end
