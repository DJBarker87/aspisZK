import AspisRRKS32Node

set_option autoImplicit false
namespace AspisRR.RoundKS32
open Aeneas Aeneas.Std AspisX1 AspisRefine
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS5 AspisRR.RoundKS6 AspisRR.RoundKS31

noncomputable section

theorem parts_separated (left right : Slice U8) (width : left.val.length = 32)
    (T : Table Bytes State) :
    AspisRows40.FinalStarts.decFinal (flatten (parts left right)) T = none := by
  rw [parts_flatten]
  apply decFinal_none
  · simp
  · intro shape
    have h := shape.2.2.2
    have e : [0x12] ++ left.val.map byteOf ++ [0xFF] ++ right.val.map byteOf =
        ([0x12] ++ left.val.map byteOf) ++ (0xFF :: right.val.map byteOf) := by simp
    have len : ([0x12] ++ left.val.map byteOf).length = 33 := by simp [width]
    rw [e, getD_append_right' _ _ _ _ (by omega), len] at h
    simp at h

#print axioms parts_separated
end
end AspisRR.RoundKS32
