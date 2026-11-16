import AspisMerkleVerdict

/-! On complete source slots, the checked words cover every padding byte. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

theorem u8Of_byteOf (b : U8) : u8Of (byteOf b) = b := by
  apply UScalar.eq_of_val_eq
  simp [u8Of,byteOf]

theorem map_bytes_zero (xs : List U8) :
    xs.map byteOf = List.replicate xs.length (0 : AspisV8R19.DuplexFrames.Byte) ↔
      xs = List.replicate xs.length 0#u8 := by
  constructor
  · intro zero
    have h := congrArg (List.map u8Of) zero
    simpa [List.map_map, Function.comp_def, u8Of_byteOf, List.map_id,
      List.map_replicate, show u8Of (0 : AspisV8R19.DuplexFrames.Byte) = 0#u8 by rfl] using h
  · intro zero
    have h := congrArg (List.map byteOf) zero
    simpa only [List.map_replicate,
      show byteOf 0#u8 = (0 : AspisV8R19.DuplexFrames.Byte) by rfl] using h

theorem merkle_verdict_done_aligned
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (root_ok : Bool) (used : Usize) (nodes : Slice U8)
    (available : used.val ≤ nodes.val.length) (aligned : (nodes.val.length-used.val)%8 = 0) :
    aspis_r1_cost_probe.verifier.candidate.merkle_verdict
      (.Done root_ok used) nodes = .ok (
        if (nodes.val.map byteOf).drop used.val =
            List.replicate (nodes.val.length-used.val) (0 : AspisV8R19.DuplexFrames.Byte) then
          if root_ok then .Ok () else .Err aspis_r1_cost_probe.verifier.Error.Merkle
        else .Err aspis_r1_cost_probe.verifier.Error.Parse) := by
  have complete : fullWordsPrefix (nodes.val.drop used.val) = nodes.val.drop used.val := by
    have tailAligned : (nodes.val.drop used.val).length%8 = 0 := by simpa only [List.length_drop] using aligned
    simp only [fullWordsPrefix, tailAligned, Nat.sub_zero, List.take_length]
  have zeroIff : (nodes.val.map byteOf).drop used.val =
      List.replicate (nodes.val.length-used.val) (0 : AspisV8R19.DuplexFrames.Byte) ↔
      nodes.val.drop used.val = List.replicate (nodes.val.drop used.val).length 0#u8 := by
    simpa only [List.map_drop, List.length_drop] using map_bytes_zero (nodes.val.drop used.val)
  rw [merkle_verdict_refines ContractAny]
  simp only [if_pos available, complete]
  by_cases zero : nodes.val.drop used.val = List.replicate (nodes.val.drop used.val).length 0#u8
  · have zeroBytes := zeroIff.mpr zero
    have noNonzero : ¬ nodes.val.drop used.val ≠ List.replicate (nodes.val.drop used.val).length 0#u8 := fun h => h zero
    simp only [if_pos zeroBytes, if_neg noNonzero]
  · have noZeroBytes : ¬ (nodes.val.map byteOf).drop used.val =
        List.replicate (nodes.val.length-used.val) (0 : AspisV8R19.DuplexFrames.Byte) :=
        fun h => zero (zeroIff.mp h)
    simp only [if_neg noZeroBytes, if_pos zero]

#print axioms u8Of_byteOf
#print axioms map_bytes_zero
#print axioms merkle_verdict_done_aligned
end AspisRefine.Merkle
end
