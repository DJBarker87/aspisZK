import R2LEffectsTapeShape
import R2LMaterialLeafSalt

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Prelude AspisRR.Fixed
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 800000
/-- Bounded literal check; no sampler, hash or recurrence is evaluated. -/
theorem source_seed_ascii :
    "aspis:state-only:pool-v1:source-seed:v1".toUTF8.toList = ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,115,111,117,114,99,101,45,115,101,101,100,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:pool-v1:source-seed:v1".toUTF8.size = 39 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem source_seed_domain_bytes :
    POOL_V1_SOURCE_SEED_DOMAIN.val.map sourceByte = ascii "aspis:state-only:pool-v1:source-seed:v1" := by
  simp only [POOL_V1_SOURCE_SEED_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,source_seed_ascii]
  decide
/-- Bounded literal check; no sampler, hash or recurrence is evaluated. -/
theorem attempt_binding_ascii :
    "aspis:state-only:pool-v1:private-attempt-binding:v1".toUTF8.toList = ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,112,114,105,118,97,116,101,45,97,116,116,101,109,112,116,45,98,105,110,100,105,110,103,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:pool-v1:private-attempt-binding:v1".toUTF8.size = 51 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem attempt_binding_domain_bytes :
    POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN.val.map sourceByte = ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" := by
  simp only [POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,attempt_binding_ascii]
  decide
/-- Bounded literal check; no sampler, hash or recurrence is evaluated. -/
theorem wire_descriptor_ascii :
    "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203".toUTF8.toList = ([112,114,111,102,105,108,101,61,112,111,111,108,45,118,49,45,116,97,103,55,51,59,103,101,110,101,114,97,116,111,114,115,61,72,50,54,44,71,50,55,44,68,50,56,59,102,97,99,116,111,114,68,61,48,59,114,111,119,115,61,49,48,50,52,59,99,49,61,49,54,59,115,101,108,101,99,116,101,100,61,50,56,59,116,104,101,116,97,61,50,57,59,113,117,101,114,105,101,115,61,49,54,59,102,105,114,115,116,45,99,97,112,61,50,48,51] : List UInt8) := by
  have size : "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203".toUTF8.size = 116 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem wire_descriptor_domain_bytes :
    POOL_V1_PRIVATE_WIRE_DESCRIPTOR.val.map sourceByte = ascii "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203" := by
  simp only [POOL_V1_PRIVATE_WIRE_DESCRIPTOR,Array.to_slice,Slice.from_val,Array.make_val,ascii,wire_descriptor_ascii]
  decide
/-- Bounded literal check; no sampler, hash or recurrence is evaluated. -/
theorem d_seed_ascii :
    "aspis:state-only:pool-v1:zero-factor-d-seed:v1".toUTF8.toList = ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,122,101,114,111,45,102,97,99,116,111,114,45,100,45,115,101,101,100,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:pool-v1:zero-factor-d-seed:v1".toUTF8.size = 46 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem d_seed_domain_bytes :
    POOL_V1_D_SEED_DOMAIN.val.map sourceByte = ascii "aspis:state-only:pool-v1:zero-factor-d-seed:v1" := by
  simp only [POOL_V1_D_SEED_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,d_seed_ascii]
  decide
/-- Bounded literal check; no sampler, hash or recurrence is evaluated. -/
theorem leaf_salt_ascii :
    "aspis:state-only:private-leaf-salt:v1".toUTF8.toList = ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,108,101,97,102,45,115,97,108,116,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:private-leaf-salt:v1".toUTF8.size = 37 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem leaf_salt_domain_bytes :
    LEAF_SALT_DOMAIN.val.map sourceByte = ascii "aspis:state-only:private-leaf-salt:v1" := by
  simp only [LEAF_SALT_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,leaf_salt_ascii]
  decide
/-- Pure core checked first over an arbitrary natural word on the Mac. -/
theorem narrowed_salt_bytes (n : Nat) (bound : n < 2^32) :
  [n % 256,
   (n / 256 % 16777216) % 256,
   ((n / 256 % 16777216) / 256 % 65536) % 256,
   (((n / 256 % 16777216) / 256 % 65536) / 256 % 256) % 256] =
  (List.range 4).map (fun i => n / 256^i % 256) := by
  have h1 : n / 256 % 16777216 = n / 256 := Nat.mod_eq_of_lt (by omega)
  have h2 : n / 256 / 256 % 65536 = n / 256 / 256 := Nat.mod_eq_of_lt (by omega)
  have h3 : n / 256 / 256 / 256 % 256 = n / 256 / 256 / 256 := Nat.mod_eq_of_lt (by omega)
  rw [h1,h2,h3]
  simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,Nat.reducePow,Nat.div_one,
    Nat.div_div_eq_div_mul,Nat.reduceMul]

/-- Every native U32 index, including large indices: four little-endian bytes. -/
theorem salt_index_bytes (index : U32) :
    (core.num.U32.to_le_bytes index).val.map sourceByte = le index.val 4 := by
  apply List.map_injective_iff.mpr Fin.val_injective
  simp only [core.num.U32.to_le_bytes,Array.from_val,List.map_map,Function.comp_def,
    sourceByte_val,le]
  change index.bv.toLEBytes.map (fun b => b.toNat) =
    (List.range 4).map (fun i => index.val / 256^i % 256)
  repeat' (rw [BitVec.toLEBytes]; simp only [UScalarTy.U32_numBits_eq,gt_iff_lt,
    Nat.reduceLT,Nat.reduceSub,ite_true,ite_false])
  simp only [List.map_cons,List.map_nil,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.reducePow]
  exact narrowed_salt_bytes index.val index.lt_succ_max

def sourceSeedParts (binding : Array U8 32#usize) (encoded : Array U8 81#usize)
    (entropy : Slice U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [POOL_V1_SOURCE_SEED_DOMAIN,
    Array.to_slice binding,Array.to_slice encoded,entropy])

def privateBindingParts (binding : Array U8 32#usize) (encoded : Array U8 81#usize) :
    Slice (Slice U8) := Array.to_slice (Array.make 4#usize
      [POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN,Array.to_slice binding,
        Array.to_slice encoded,POOL_V1_PRIVATE_WIRE_DESCRIPTOR])

def dSeedParts (binding : Array U8 32#usize) (seed : Slice U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [POOL_V1_D_SEED_DOMAIN,Array.to_slice binding,seed])

def leafSaltParts (binding nonce : Array U8 32#usize) (tag : U8) (index : U32)
    (seed : Slice U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 6#usize [LEAF_SALT_DOMAIN,Array.to_slice binding,
    Array.to_slice nonce,Array.to_slice (Array.make 1#usize [tag]),
    Array.to_slice (core.num.U32.to_le_bytes index),seed])

/-- Only the independent context-byte binding remains explicit here. The seed
and entropy carriers are the actual supplied bytes, not an arbitrary address. -/
theorem source_seed_model_address (binding statement nonce root : State)
    (encoded : Array U8 81#usize)
    (contextBytesEq : encoded.val.map sourceByte = contextBytes statement nonce) :
    digestAddress (sourceSeedParts (sourceState binding) encoded (Array.to_slice (sourceState root))) =
      (ExtraFrame.sourceSeed binding statement nonce root).address := by
  simp only [digestAddress,sourceSeedParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    source_seed_domain_bytes,contextBytesEq,ExtraFrame.address,List.append_assoc]

theorem private_binding_model_address (binding statement nonce : State)
    (encoded : Array U8 81#usize)
    (contextBytesEq : encoded.val.map sourceByte = contextBytes statement nonce) :
    digestAddress (privateBindingParts (sourceState binding) encoded) =
      (ExtraFrame.attemptBinding binding statement nonce).address := by
  simp only [digestAddress,privateBindingParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    attempt_binding_domain_bytes,wire_descriptor_domain_bytes,contextBytesEq,
    ExtraFrame.address,descriptor,List.append_assoc]

theorem d_seed_model_address (binding seed : State) :
    digestAddress (dSeedParts (sourceState binding) (Array.to_slice (sourceState seed))) =
      (ExtraFrame.dSeed binding seed).address := by
  simp only [digestAddress,dSeedParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    d_seed_domain_bytes,ExtraFrame.address,List.append_assoc]

theorem leaf_salt_model_address (binding nonce seed : State) (tag : U8) (index : U32) :
    digestAddress (leafSaltParts (sourceState binding) (sourceState nonce) tag index
      (Array.to_slice (sourceState seed))) =
      (ExtraFrame.salt binding nonce (sourceByte tag) index.val seed).address := by
  simp only [digestAddress,leafSaltParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    List.map_cons,List.map_nil,leaf_salt_domain_bytes,salt_index_bytes,
    ExtraFrame.address,List.append_assoc]
#print axioms source_seed_ascii
#print axioms source_seed_domain_bytes
#print axioms attempt_binding_ascii
#print axioms attempt_binding_domain_bytes
#print axioms wire_descriptor_ascii
#print axioms wire_descriptor_domain_bytes
#print axioms d_seed_ascii
#print axioms d_seed_domain_bytes
#print axioms leaf_salt_ascii
#print axioms leaf_salt_domain_bytes
#print axioms narrowed_salt_bytes
#print axioms salt_index_bytes
#print axioms source_seed_model_address
#print axioms private_binding_model_address
#print axioms d_seed_model_address
#print axioms leaf_salt_model_address
end PTOP.R2L.Material
end
