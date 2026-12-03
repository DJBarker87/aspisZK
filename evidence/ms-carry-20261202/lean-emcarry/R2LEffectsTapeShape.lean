import R2LEffectsOracle

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Prelude
set_option autoImplicit false

/-- The byte adapter neither truncates nor changes any emitted u8. -/
theorem sourceByte_val (b : U8) : (sourceByte b).val = b.val := by
  exact Nat.mod_eq_of_lt b.lt_succ_max

theorem sourceByte_ofNat (b : AspisV8R19.DuplexFrames.Byte) :
    sourceByte (U8.ofNatCore b.val b.isLt) = b := by
  apply Fin.ext
  rw [sourceByte_val, U8.ofNatCore_val_eq]

theorem sourceByte_injective : Function.Injective sourceByte := by
  intro a b h
  apply UScalar.eq_of_val_eq
  have hv := congrArg Fin.val h
  simpa only [sourceByte_val] using hv

/-- Array representation readback, proved symbolically for all 32 coordinates. -/
theorem sourceState_bytes (s : State) :
    (sourceState s).val.map sourceByte = bytes s := by
  simp only [sourceState, Array.make_val, bytes, List.map_ofFn]
  congr 1
  funext i
  exact sourceByte_ofNat (s i)

/-- One emitted 64-byte fill consists of two consecutive 32-byte states. -/
def sourcePair (root salt : State) : Array U8 64#usize :=
  Array.make 64#usize ((sourceState root).val ++ (sourceState salt).val)
    (by simp [sourceState, Array.make])

theorem sourcePair_bytes (root salt : State) :
    (sourcePair root salt).val.map sourceByte = bytes root ++ bytes salt := by
  simp only [sourcePair, Array.make_val, List.map_append, sourceState_bytes]

theorem sourcePair_first (root salt : State) :
    (sourcePair root salt).val.take 32 = (sourceState root).val := by
  have h : (sourceState root).val.length = 32 := by simp [sourceState, Array.make]
  change (((sourceState root).val ++ (sourceState salt).val).take 32) = _
  simpa only [h] using @List.take_left U8 (sourceState root).val (sourceState salt).val

theorem sourcePair_second (root salt : State) :
    (sourcePair root salt).val.drop 32 = (sourceState salt).val := by
  have h : (sourceState root).val.length = 32 := by simp [sourceState, Array.make]
  change (((sourceState root).val ++ (sourceState salt).val).drop 32) = _
  simpa only [h] using @List.drop_left U8 (sourceState root).val (sourceState salt).val

#print axioms sourceByte_val
#print axioms sourceByte_ofNat
#print axioms sourceByte_injective
#print axioms sourceState_bytes
#print axioms sourcePair_bytes
#print axioms sourcePair_first
#print axioms sourcePair_second
end PTOP.R2L
end
