import R2LEffectsGmExpanderFrames
import R2LEffectsBindingFrames
import R2LMaterialLeafSalt

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_entropy aspis_prover.state_only_hiding
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- Bounded ASCII domain literal for private leaf salt. -/
theorem leaf_salt_ascii :
    "aspis:state-only:private-leaf-salt:v1".toUTF8.toList =
      ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,108,101,97,102,45,115,97,108,116,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:private-leaf-salt:v1".toUTF8.size = 37 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem leaf_salt_domain_bytes :
    LEAF_SALT_DOMAIN.val.map sourceByte = ascii "aspis:state-only:private-leaf-salt:v1" := by
  simp only [LEAF_SALT_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,leaf_salt_ascii]
  decide

def leafSaltParts (binding nonce : Array U8 32#usize) (tag : U8) (index : U32) (seed : Slice U8) :
    Slice (Slice U8) :=
  Array.to_slice (Array.make 6#usize
    [LEAF_SALT_DOMAIN, Array.to_slice binding, Array.to_slice nonce,
     Array.to_slice (Array.make 1#usize [tag]),
     Array.to_slice (core.num.U32.to_le_bytes index), seed])

/-- Exact six-part model address for ExtraFrame.salt. -/
theorem source_leaf_salt_address (attemptBinding nonce : State) (tag : U8) (index : U32) (seed : State) :
    digestAddress (leafSaltParts (sourceState attemptBinding) (sourceState nonce) tag index
      (Array.to_slice (sourceState seed))) =
      (ExtraFrame.salt attemptBinding nonce (sourceByte tag) index.val seed).address := by
  simp only [digestAddress,leafSaltParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,
    sourceState_bytes,leaf_salt_domain_bytes,u32_le_bytes,ExtraFrame.address,List.append_assoc]

/-- Complete Program for derive_pool_v1_leaf_salt_with_digest, preserving context
validation, the repeated attempt-binding digest, the zeroizing as_ref, and the
six-part salt digest, with an arbitrary residual continuation. -/
def leafSaltProgram {A : Type} (self : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext) (tag : U8) (index : U32)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram (ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context) fun checked =>
    match checked with
    | .Err err => next (.Err err)
    | .Ok _ =>
      privateBindingProgram self.precommit_binding context fun binding =>
        resultProgram (zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
          (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          self.leaf_salt_seed) fun seed =>
          .ask (digestAddress (leafSaltParts binding self.mask_nonce tag index seed)) fun answer =>
            next (.Ok (sourceState answer))

/-- Exact source equation for derive_pool_v1_leaf_salt_with_digest under oracleDigest. -/
theorem leaf_salt_source_program {A : Type} (oracle : Hash)
    (self : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (tag : U8) (index : U32)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError → Program Bytes State (Result A)) :
    Aeneas.Std.bind (ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
        oracleDigest self oracle context tag index)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (leafSaltProgram self context tag index next)).2 := by
  rw [Material.derive_leaf_salt]
  unfold Material.leafSalt leafSaltProgram
  simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
  apply effect_bind_congr
  intro checked
  rw [Material.tryValue_match]
  cases checked with
  | Err err => simp only [bind_ok]
  | Ok u =>
    simp only [Std.bind_assoc]
    rw [← private_binding_source_program oracle self.precommit_binding context]
    apply effect_bind_congr
    intro binding
    simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
    apply effect_bind_congr
    intro seed
    simp only [oracleDigest, bind_ok, eval, leafSaltParts]

/-- Exact two-frame model Program when validation and Zeroizing as_ref succeed.
Preserves the repeated attemptBinding occurrence followed by ExtraFrame.salt. -/
theorem leaf_salt_model_program {A : Type} (self : ReservedStateOnlyAttemptSecrets)
    (precommit statement nonce seed : State) (tag : U8) (index : U32)
    (valid : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self
      (timedSourceContext (sourceState statement) (sourceState nonce)) = ok (.Ok ()))
    (precommitEq : self.precommit_binding = sourceState precommit)
    (nonceEq : self.mask_nonce = sourceState nonce)
    (seedEq : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.leaf_salt_seed = ok (Array.to_slice (sourceState seed)))
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError → Program Bytes State (Result A)) :
    leafSaltProgram self (timedSourceContext (sourceState statement) (sourceState nonce)) tag index next =
      .ask (ExtraFrame.attemptBinding precommit statement nonce).address fun ab =>
        .ask (ExtraFrame.salt ab nonce (sourceByte tag) index.val seed).address fun salt =>
          next (.Ok (sourceState salt)) := by
  simp only [leafSaltProgram, valid, result_program_ok, precommitEq, private_binding_model_program,
    seedEq, nonceEq]
  congr 1
  funext ab
  rw [source_leaf_salt_address]

/-- Exact two-occurrence trace for derive_pool_v1_leaf_salt_with_digest, preserving
all suffix occurrences. -/
theorem leaf_salt_trace {A : Type} (oracle : Hash) (self : ReservedStateOnlyAttemptSecrets)
    (precommit statement nonce seed : State) (tag : U8) (index : U32)
    (valid : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self
      (timedSourceContext (sourceState statement) (sourceState nonce)) = ok (.Ok ()))
    (precommitEq : self.precommit_binding = sourceState precommit)
    (nonceEq : self.mask_nonce = sourceState nonce)
    (seedEq : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.leaf_salt_seed = ok (Array.to_slice (sourceState seed)))
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError → Program Bytes State (Result A)) :
    let abAddr := (ExtraFrame.attemptBinding precommit statement nonce).address
    let saltAddr := (ExtraFrame.salt (oracle abAddr) nonce (sourceByte tag) index.val seed).address
    let tail := eval oracle (next (.Ok (sourceState (oracle saltAddr))))
    eval oracle (leafSaltProgram self (timedSourceContext (sourceState statement) (sourceState nonce))
        tag index next) =
      ([(abAddr, oracle abAddr), (saltAddr, oracle saltAddr)] ++ tail.1, tail.2) := by
  rw [leaf_salt_model_program self precommit statement nonce seed tag index valid precommitEq nonceEq seedEq]
  rfl

#print axioms source_leaf_salt_address
#print axioms leaf_salt_source_program
#print axioms leaf_salt_model_program
#print axioms leaf_salt_trace
end PTOP.R2L.Gm
end
