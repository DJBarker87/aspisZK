import R2LEffectsContextModel
import R2LMaterialBinding

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude
set_option autoImplicit false

/-- One bounded ASCII literal; no large recurrence is reduced. -/
theorem private_binding_ascii :
    "aspis:state-only:pool-v1:private-attempt-binding:v1".toUTF8.toList = ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,112,114,105,118,97,116,101,45,97,116,116,101,109,112,116,45,98,105,110,100,105,110,103,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:pool-v1:private-attempt-binding:v1".toUTF8.size = 51 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem private_binding_bytes :
    POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN.val.map sourceByte = ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" := by
  simp only [POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,private_binding_ascii]
  decide

/-- One bounded ASCII literal; no large recurrence is reduced. -/
theorem wire_descriptor_ascii :
    "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203".toUTF8.toList = ([112,114,111,102,105,108,101,61,112,111,111,108,45,118,49,45,116,97,103,55,51,59,103,101,110,101,114,97,116,111,114,115,61,72,50,54,44,71,50,55,44,68,50,56,59,102,97,99,116,111,114,68,61,48,59,114,111,119,115,61,49,48,50,52,59,99,49,61,49,54,59,115,101,108,101,99,116,101,100,61,50,56,59,116,104,101,116,97,61,50,57,59,113,117,101,114,105,101,115,61,49,54,59,102,105,114,115,116,45,99,97,112,61,50,48,51] : List UInt8) := by
  have size : "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203".toUTF8.size = 116 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem wire_descriptor_bytes :
    POOL_V1_PRIVATE_WIRE_DESCRIPTOR.val.map sourceByte = ascii "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203" := by
  simp only [POOL_V1_PRIVATE_WIRE_DESCRIPTOR,Array.to_slice,Slice.from_val,Array.make_val,ascii,wire_descriptor_ascii]
  decide

/-- One bounded ASCII literal; no large recurrence is reduced. -/
theorem source_seed_ascii :
    "aspis:state-only:pool-v1:source-seed:v1".toUTF8.toList = ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,115,111,117,114,99,101,45,115,101,101,100,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:pool-v1:source-seed:v1".toUTF8.size = 39 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem source_seed_bytes :
    POOL_V1_SOURCE_SEED_DOMAIN.val.map sourceByte = ascii "aspis:state-only:pool-v1:source-seed:v1" := by
  simp only [POOL_V1_SOURCE_SEED_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,source_seed_ascii]
  decide

def privateBindingParts (binding : Array U8 32#usize) (encoded : Array U8 81#usize) :
    Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN,
    Array.to_slice binding,Array.to_slice encoded,POOL_V1_PRIVATE_WIRE_DESCRIPTOR])

/-- Exact four-part frame, including the complete pinned descriptor. -/
theorem source_private_binding_address (binding statement nonce : State) :
    digestAddress (privateBindingParts (sourceState binding)
      (contextEncoding (timedSourceContext (sourceState statement) (sourceState nonce)))) =
      (ExtraFrame.attemptBinding binding statement nonce).address := by
  simp only [digestAddress,privateBindingParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    private_binding_bytes,wire_descriptor_bytes,context_model_bytes,ExtraFrame.address,descriptor,
    List.append_assoc]

/-- The source-seed address is attached; its position after successful material
construction must still be extracted from reserve_and_build's whole execution. -/
theorem source_source_seed_address (binding statement nonce root : State) :
    digestAddress (Array.to_slice (Array.make 4#usize [POOL_V1_SOURCE_SEED_DOMAIN,
      Array.to_slice (sourceState binding),
      Array.to_slice (contextEncoding (timedSourceContext (sourceState statement) (sourceState nonce))),
      Array.to_slice (sourceState root)])) =
      (ExtraFrame.sourceSeed binding statement nonce root).address := by
  simp only [digestAddress,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    source_seed_bytes,context_model_bytes,ExtraFrame.address,List.append_assoc]

def privateBindingProgram {A : Type} (binding : Array U8 32#usize)
    (context : StateOnlyHidingContext)
    (next : Array U8 32#usize → Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  resultProgram (StateOnlyHidingContext.encode context) fun encoded =>
    .ask (digestAddress (privateBindingParts binding encoded)) fun answer => next (sourceState answer)

/-- Exact native call with an arbitrary suffix, including every raw outcome. -/
theorem private_binding_source_program {A : Type} (oracle : Hash)
    (binding : Array U8 32#usize) (context : StateOnlyHidingContext)
    (next : Array U8 32#usize → Program Bytes State (Result A)) :
    Aeneas.Std.bind (pool_v1_private_attempt_binding_with_digest oracleDigest oracle binding context)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (privateBindingProgram binding context next)).2 := by
  rw [Material.private_binding]
  simp only [privateBindingProgram,result_program_eval,Std.bind_assoc]
  apply effect_bind_congr
  intro encoded
  simp only [oracleDigest,bind_ok,eval,privateBindingParts]

/-- Program equality retains repetitions; it does not grant fresh oracle mass. -/
theorem private_binding_model_program {A : Type} (binding statement nonce : State)
    (next : Array U8 32#usize → Program Bytes State (Result A)) :
    privateBindingProgram (sourceState binding)
      (timedSourceContext (sourceState statement) (sourceState nonce)) next =
    .ask (ExtraFrame.attemptBinding binding statement nonce).address
      (fun answer => next (sourceState answer)) := by
  simp only [privateBindingProgram,context_encode_source,result_program_ok,source_private_binding_address]

theorem private_binding_trace {A : Type} (oracle : Hash) (binding statement nonce : State)
    (next : Array U8 32#usize → Program Bytes State (Result A)) :
    let address := (ExtraFrame.attemptBinding binding statement nonce).address
    let tail := eval oracle (next (sourceState (oracle address)))
    eval oracle (privateBindingProgram (sourceState binding)
      (timedSourceContext (sourceState statement) (sourceState nonce)) next) =
      ((address,oracle address)::tail.1,tail.2) := by
  rw [private_binding_model_program]
  rfl

#print axioms private_binding_ascii
#print axioms private_binding_bytes
#print axioms wire_descriptor_ascii
#print axioms wire_descriptor_bytes
#print axioms source_seed_ascii
#print axioms source_seed_bytes
#print axioms source_private_binding_address
#print axioms source_source_seed_address
#print axioms private_binding_source_program
#print axioms private_binding_model_program
#print axioms private_binding_trace
end PTOP.R2L
end
