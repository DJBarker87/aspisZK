import R2LEffectsContextModel
import R2LMaterialMaskSeed

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

/-- Bounded 37-byte literal, checked independently of any source recurrence. -/
theorem mask_seed_ascii :
    "aspis:state-only:private-mask-seed:v1".toUTF8.toList =
      ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,
        114,105,118,97,116,101,45,109,97,115,107,45,115,101,101,100,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:private-mask-seed:v1".toUTF8.size = 37 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem mask_seed_domain_bytes :
    MASK_SEED_DOMAIN.val.map sourceByte = ascii "aspis:state-only:private-mask-seed:v1" := by
  simp only [MASK_SEED_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,mask_seed_ascii]
  decide

def maskSeedParts (binding : Array U8 32#usize) (encoded : Array U8 81#usize)
    (root : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [MASK_SEED_DOMAIN,Array.to_slice binding,
    Array.to_slice encoded,Array.to_slice root])

/-- The actual four slices match the model frame at every input. -/
theorem source_mask_seed_address (binding statement nonce root : State) :
    digestAddress (maskSeedParts (sourceState binding)
      (contextEncoding (timedSourceContext (sourceState statement) (sourceState nonce)))
      (sourceState root)) = (ExtraFrame.maskSeed binding statement nonce root).address := by
  simp only [digestAddress,maskSeedParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    mask_seed_domain_bytes,context_model_bytes,ExtraFrame.address,List.append_assoc]

/-- Reify the source comparison before its single digest. The continuation
retains errors as well as success and may perform arbitrary further reads. -/
def maskSeedProgram {A : Type} (binding : Array U8 32#usize)
    (context : StateOnlyHidingContext) (root : Array U8 32#usize)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  resultProgram (core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 root
    (Array.repeat 32#usize 0#u8)) fun isZero =>
      if isZero then next (.Err .ZeroPrivateEntropy) else
        resultProgram (StateOnlyHidingContext.encode context) fun encoded =>
          .ask (digestAddress (maskSeedParts binding encoded root)) fun answer =>
            next (.Ok (sourceState answer))

/-- Whole raw source-result equation; no returningness or oracle law is assumed
for the continuation, and no zero-entropy refusal is removed. -/
theorem mask_seed_source_program {A : Type} (oracle : Hash)
    (binding root : Array U8 32#usize) (context : StateOnlyHidingContext)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (derive_state_only_mask_seed_from_entropy_ref oracleDigest oracle binding context root)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (maskSeedProgram binding context root next)).2 := by
  rw [Material.mask_seed]
  simp only [maskSeedProgram,result_program_eval,bind_tc_eq,Std.bind_assoc]
  apply effect_bind_congr
  intro isZero
  cases isZero <;> simp only [Bool.false_eq_true,ite_false,ite_true,bind_ok,bind_tc_eq,Std.bind_assoc,result_program_eval]
  apply effect_bind_congr
  intro encoded
  simp only [oracleDigest,bind_ok,eval,maskSeedParts]

/-- Exact model frame PROGRAM, retaining the source's pre-hash zero refusal. -/
theorem mask_seed_model_program {A : Type} (binding statement nonce root : State)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    maskSeedProgram (sourceState binding)
      (timedSourceContext (sourceState statement) (sourceState nonce)) (sourceState root) next =
    if nonzero root then
      .ask (ExtraFrame.maskSeed binding statement nonce root).address
        (fun answer => next (.Ok (sourceState answer)))
    else next (.Err .ZeroPrivateEntropy) := by
  simp only [maskSeedProgram,byte_array_eq,sourceState_eq_zero_iff,result_program_ok,
    context_encode_source,source_mask_seed_address]
  by_cases hn : nonzero root <;> simp only [hn,not_true_eq_false,not_false_eq_true,
    decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true]

/-- Ordered occurrence statement with the complete arbitrary suffix retained. -/
theorem mask_seed_trace {A : Type} (oracle : Hash) (binding statement nonce root : State)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) (nonzeroRoot : nonzero root) :
    let address := (ExtraFrame.maskSeed binding statement nonce root).address
    let tail := eval oracle (next (.Ok (sourceState (oracle address))))
    eval oracle (maskSeedProgram (sourceState binding)
      (timedSourceContext (sourceState statement) (sourceState nonce)) (sourceState root) next) =
      ((address,oracle address)::tail.1,tail.2) := by
  rw [mask_seed_model_program,if_pos nonzeroRoot]
  rfl

#print axioms mask_seed_ascii
#print axioms mask_seed_domain_bytes
#print axioms source_mask_seed_address
#print axioms mask_seed_source_program
#print axioms mask_seed_model_program
#print axioms mask_seed_trace
end PTOP.R2L
end
