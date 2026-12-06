import AspisMerkleCountedVerdict
import AspisMerkleAlignedVerdict
import AspisMerkleModelTail

/-! Actual counted/verdict composition versus the existing model tailB. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

theorem countedVerdictCall_tailB
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (p : Parsed) (kind cap start : Nat)
    (idx : Indices) (val : Digests) (n : Usize) (slot : Slice U8)
    (bound : n.val ≤ 22)
    (wire : slice p.wire start (32*cap) = slot.val.map byteOf)
    (complete : slot.val.length = 32*cap) :
    (countedVerdictCall H (bytesOf (committedRoot p kind)) idx val n slot = .ok (.Ok ())) ↔
      (eval H (AspisOneTx.tailB 22 cap start p kind (livePrefix idx val n.val))).2 = true := by
  rw [countedVerdictCall_model ContractAny H _ idx val n slot bound]
  rw [tailB_full_slot H p kind cap start (livePrefix idx val n.val) (slot.val.map byteOf)
    wire (by simpa only [List.length_map] using complete)]
  simp only [stateOf_bytesOf]
  by_cases good : AspisOneTx.wellFormedB 22 ((livePrefix idx val n.val).map Prod.fst)
  · simp only [if_pos good]
    cases outcome : (eval H (runLevels 18 (livePrefix idx val n.val) (slot.val.map byteOf))).2 with
    | none => simp
    | some result =>
      rcases result with ⟨out,remaining⟩
      simp only [outcome]
      let count := nodeCount 18 ((livePrefix idx val n.val).map Prod.fst)
      have available := runLevels_available 18 H (livePrefix idx val n.val)
        (slot.val.map byteOf) out remaining outcome
      have countBound : count ≤ cap := by
        simp only [List.length_map] at available
        dsimp only [count]
        omega
      have aligned : (slot.val.drop (32*count)).length%8 = 0 := by
        simp only [List.length_drop,complete]
        omega
      have fullWords : fullWordsPrefix (slot.val.drop (32*count)) = slot.val.drop (32*count) := by
        simp only [fullWordsPrefix,aligned,Nat.sub_zero,List.take_length]
      have tailLength : (slot.val.drop (32*count)).length = 32*(cap-count) := by
        simp only [List.length_drop,complete]
        omega
      have zeroIff : (slot.val.map byteOf).drop (32*count) =
          List.replicate (32*(cap-count)) (0 : AspisV8R19.DuplexFrames.Byte) ↔
          slot.val.drop (32*count) = List.replicate (slot.val.drop (32*count)).length 0#u8 := by
        simpa only [List.map_drop,tailLength] using map_bytes_zero (slot.val.drop (32*count))
      change ((.ok (if fullWordsPrefix (slot.val.drop (32*count)) ≠
          List.replicate (fullWordsPrefix (slot.val.drop (32*count))).length 0#u8 then
            .Err aspis_r1_cost_probe.verifier.Error.Parse
          else if rootMatches (committedRoot p kind) out then .Ok ()
            else .Err aspis_r1_cost_probe.verifier.Error.Merkle) : Result MerkleResult) = .ok (.Ok ())) ↔ _
      rw [fullWords]
      by_cases zero : slot.val.drop (32*count) = List.replicate (slot.val.drop (32*count)).length 0#u8
      · have zeroBytes := zeroIff.mpr zero
        dsimp only [count] at zeroBytes
        have noNonzero : ¬ slot.val.drop (32*count) ≠
            List.replicate (slot.val.drop (32*count)).length 0#u8 := fun h => h zero
        simp only [if_neg noNonzero,if_pos zeroBytes]
        cases rootMatches (committedRoot p kind) out <;> simp
      · have noZeroBytes : ¬ (slot.val.map byteOf).drop (32*count) =
            List.replicate (32*(cap-count)) (0 : AspisV8R19.DuplexFrames.Byte) := fun h => zero (zeroIff.mp h)
        dsimp only [count] at noZeroBytes
        simp only [if_pos zero,if_neg noZeroBytes]
        simp
  · simp [good]

#print axioms countedVerdictCall_tailB
end AspisRefine.Merkle
end
