import AspisMerkleLevelStep

/-! The supplied sibling's source slice is exactly the model decoder payload. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def siblingDigest (slot : Slice U8) (at_ : Nat) (enough : at_+32 ≤ slot.val.length) : DigestBytes :=
  Array.from ((slot.val.drop at_).take 32) (by simp; omega)

theorem bytes_stateOf (v : DigestBytes) : bytes (stateOf v) = v.val.map byteOf := by
  have h := Transcript.bytesOf_bytes (stateOf v)
  change (bytesOf (stateOf v)).val.map byteOf = bytes (stateOf v) at h
  rw [bytesOf_stateOf] at h
  exact h.symm

theorem decode_sibling (slot : Slice U8) (at_ : Nat) :
    AspisR1.SemanticRecordCodec.decodeState
      (((slot.val.map byteOf).drop at_).take 32) =
      if h : at_+32 ≤ slot.val.length then some (stateOf (siblingDigest slot at_ h)) else none := by
  by_cases enough : at_+32 ≤ slot.val.length
  · rw [dif_pos enough]
    have payload : ((slot.val.map byteOf).drop at_).take 32 =
        bytes (stateOf (siblingDigest slot at_ enough)) := by
      simp only [bytes_stateOf, siblingDigest, Array.from_val, List.map_take, List.map_drop]
    rw [payload, AspisR1.SemanticRecordCodec.decodeState_bytes]
  · rw [dif_neg enough]
    have short : (((slot.val.map byteOf).drop at_).take 32).length ≠ 32 := by
      simp only [List.length_take, List.length_drop, List.length_map]
      omega
    simp [AspisR1.SemanticRecordCodec.decodeState, short]
    omega

theorem hashSlices_sibling_right (H : Oracle) (v : DigestBytes) (slot : Slice U8)
    (at_ : Nat) (enough : at_+32 ≤ slot.val.length) :
    hashSlices H (Array.to_slice v) (siblingSlice slot at_) =
      parentDigest H v (siblingDigest slot at_ enough) := by
  have hs : siblingSlice slot at_ = Array.to_slice (siblingDigest slot at_ enough) := by
    apply Slice.ext
    simp [siblingSlice, siblingDigest, Array.to_slice]
  rw [hs]
  change bytesOf (H (flatten (parentParts v (siblingDigest slot at_ enough)))) = _
  have frame := parent_frame (stateOf v) (stateOf (siblingDigest slot at_ enough))
  simpa only [bytesOf_stateOf, parentDigest] using congrArg (fun b => bytesOf (H b)) frame

theorem hashSlices_sibling_left (H : Oracle) (v : DigestBytes) (slot : Slice U8)
    (at_ : Nat) (enough : at_+32 ≤ slot.val.length) :
    hashSlices H (siblingSlice slot at_) (Array.to_slice v) =
      parentDigest H (siblingDigest slot at_ enough) v := by
  have hs : siblingSlice slot at_ = Array.to_slice (siblingDigest slot at_ enough) := by
    apply Slice.ext
    simp [siblingSlice, siblingDigest, Array.to_slice]
  rw [hs]
  change bytesOf (H (flatten (parentParts (siblingDigest slot at_ enough) v))) = _
  have frame := parent_frame (stateOf (siblingDigest slot at_ enough)) (stateOf v)
  simpa only [bytesOf_stateOf, parentDigest] using congrArg (fun b => bytesOf (H b)) frame

#print axioms bytes_stateOf
#print axioms decode_sibling
#print axioms hashSlices_sibling_right
#print axioms hashSlices_sibling_left
end AspisRefine.Merkle
end
