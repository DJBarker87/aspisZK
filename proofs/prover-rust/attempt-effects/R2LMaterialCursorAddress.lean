import R2LMaterialSeedAddresses
import R2LMaterialMaskBlock

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep PVSim.Prelude
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

theorem eight_bytes (n : Nat) (bound : n < 2^64) :
  [(n) % 256,
   ((n) / 256 % 72057594037927936) % 256,
   (((n) / 256 % 72057594037927936) / 256 % 281474976710656) % 256,
   ((((n) / 256 % 72057594037927936) / 256 % 281474976710656) / 256 % 1099511627776) % 256,
   (((((n) / 256 % 72057594037927936) / 256 % 281474976710656) / 256 % 1099511627776) / 256 % 4294967296) % 256,
   ((((((n) / 256 % 72057594037927936) / 256 % 281474976710656) / 256 % 1099511627776) / 256 % 4294967296) / 256 % 16777216) % 256,
   (((((((n) / 256 % 72057594037927936) / 256 % 281474976710656) / 256 % 1099511627776) / 256 % 4294967296) / 256 % 16777216) / 256 % 65536) % 256,
   ((((((((n) / 256 % 72057594037927936) / 256 % 281474976710656) / 256 % 1099511627776) / 256 % 4294967296) / 256 % 16777216) / 256 % 65536) / 256 % 256) % 256] =
    (List.range 8).map (fun i => n / 256^i % 256) := by
  have h1 : (n/256) % 72057594037927936 = n/256 := Nat.mod_eq_of_lt (by omega)
  have h2 : (n/256/256) % 281474976710656 = n/256/256 := Nat.mod_eq_of_lt (by omega)
  have h3 : (n/256/256/256) % 1099511627776 = n/256/256/256 := Nat.mod_eq_of_lt (by omega)
  have h4 : (n/256/256/256/256) % 4294967296 = n/256/256/256/256 := Nat.mod_eq_of_lt (by omega)
  have h5 : (n/256/256/256/256/256) % 16777216 = n/256/256/256/256/256 := Nat.mod_eq_of_lt (by omega)
  have h6 : (n/256/256/256/256/256/256) % 65536 = n/256/256/256/256/256/256 := Nat.mod_eq_of_lt (by omega)
  have h7 : (n/256/256/256/256/256/256/256) % 256 = n/256/256/256/256/256/256/256 := Nat.mod_eq_of_lt (by omega)
  rw [h1,h2,h3,h4,h5,h6,h7]
  simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,Nat.reducePow,Nat.div_one,
    Nat.div_div_eq_div_mul,Nat.reduceMul]

/-- All eight native U64 bytes, including the wrap boundary. -/
theorem cursor_counter_bytes (counter : U64) :
    (core.num.U64.to_le_bytes counter).val.map sourceByte = le counter.val 8 := by
  apply List.map_injective_iff.mpr Fin.val_injective
  simp only [core.num.U64.to_le_bytes,Array.from_val,List.map_map,Function.comp_def,
    sourceByte_val,le]
  change counter.bv.toLEBytes.map (fun b => b.toNat) =
    (List.range 8).map (fun i => counter.val / 256^i % 256)
  repeat' (rw [BitVec.toLEBytes]; simp only [UScalarTy.U64_numBits_eq,gt_iff_lt,
    Nat.reduceLT,Nat.reduceSub,ite_true,ite_false])
  simp only [List.map_cons,List.map_nil,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.reducePow]
  exact eight_bytes counter.val counter.lt_succ_max

theorem cursor_mask_ascii :
    "aspis:state-only:private-mask-expand:v1".toUTF8.toList = ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,109,97,115,107,45,101,120,112,97,110,100,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:private-mask-expand:v1".toUTF8.size = 39 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem cursor_mask_domain :
    MASK_EXPAND_DOMAIN.val.map sourceByte = ascii "aspis:state-only:private-mask-expand:v1" := by
  simp only [MASK_EXPAND_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,cursor_mask_ascii]
  decide

theorem cursor_source_ascii :
    "aspis:state-only:profile21:source-expand:v1".toUTF8.toList = ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,111,102,105,108,101,50,49,58,115,111,117,114,99,101,45,101,120,112,97,110,100,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:profile21:source-expand:v1".toUTF8.size = 43 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem cursor_source_domain :
    PROFILE21_SOURCE_EXPAND_DOMAIN.val.map sourceByte = ascii "aspis:state-only:profile21:source-expand:v1" := by
  simp only [PROFILE21_SOURCE_EXPAND_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,cursor_source_ascii]
  decide

def cursorExpandParts (domain : Slice U8) (seed : Array U8 32#usize) (counter : U64) :
    Slice (Slice U8) := Array.to_slice (Array.make 3#usize
      [domain,Array.to_slice seed,Array.to_slice (core.num.U64.to_le_bytes counter)])

theorem cursor_mask_address (seed : State) (counter : U64) :
    digestAddress (cursorExpandParts MASK_EXPAND_DOMAIN (sourceState seed) counter) =
      (ExtraFrame.expand false seed counter.val).address := by
  simp only [digestAddress,cursorExpandParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    cursor_mask_domain,cursor_counter_bytes,ExtraFrame.address,Bool.false_eq_true,
    ite_false,ite_true,List.append_assoc]

theorem cursor_source_address (seed : State) (counter : U64) :
    digestAddress (cursorExpandParts PROFILE21_SOURCE_EXPAND_DOMAIN (sourceState seed) counter) =
      (ExtraFrame.expand true seed counter.val).address := by
  simp only [digestAddress,cursorExpandParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    cursor_source_domain,cursor_counter_bytes,ExtraFrame.address,Bool.false_eq_true,
    ite_false,ite_true,List.append_assoc]

#print axioms eight_bytes
#print axioms cursor_counter_bytes
#print axioms cursor_mask_ascii
#print axioms cursor_mask_domain
#print axioms cursor_source_ascii
#print axioms cursor_source_domain
#print axioms cursor_mask_address
#print axioms cursor_source_address
end PTOP.R2L.Material
end
