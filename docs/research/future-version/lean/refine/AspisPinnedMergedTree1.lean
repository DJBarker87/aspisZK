import AspisPinnedTree1Levels
import AspisPinnedTree1HashLeaves
import AspisPinnedTree1SlotBytes
import AspisPinnedCommittedRoots
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
open OraclePortBatchDraft
attribute [local irreducible] proofBytes semanticRows runLevels hashLeaves
attribute [local irreducible] tree1Tail000
/-- Complete unchanged merged slot for tree 1, conditional ONLY on finite
recorded agreement. Real SHA-256 agreement is MEASURED in F1B, not proved here.
This model result does not assert source refinement or full acceptance. -/
theorem merged_tree1_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (AspisOneTx.verifyMerged pinnedParsed pinnedQueries 1)).2 = true := by
  have count : nodeCount 18 (tree1Live00.map Prod.fst) = 286 := tree1NodeCount00
  have len : (tree1Tail000 ++ List.replicate 320 (0 : Fin 256)).length = 9472 := by
    rw [List.length_append, tree1Tail000_length, List.length_replicate]
  have padding : (tree1Tail000 ++ List.replicate 320 (0 : Fin 256)).drop 9152 = List.replicate 320 0 := by
    rw [← tree1Tail000_length, List.drop_left]
  have take : (tree1Tail000 ++ List.replicate 320 (0 : Fin 256)).take 9152 = tree1Tail000 := by
    rw [← tree1Tail000_length, List.take_left]
  have inPlace : (eval H (AspisOneTx.verifyInPlaceB 22 (committedRoot pinnedParsed 1) tree1Live00 tree1Tail000)).2 = true := by
    have guard : AspisOneTx.wellFormedB 22 (tree1Live00.map Prod.fst) ∧ tree1Tail000.length % 32 = 0 :=
      ⟨tree1Formed, by rw [tree1Tail000_length]⟩
    rw [AspisOneTx.verifyInPlaceB, ite_eq_left guard]
    simp only [eval_bind, tree1Levels00_of_recorded H h, committed1_root, eval, and_self, decide_true]
  simp only [AspisOneTx.verifyMerged, AspisOneTx.slotB, eval_bind, tree1HashLeaves_of_recorded H h]
  change (eval H (AspisOneTx.tailB 22 296 37831 pinnedParsed 1 tree1Live00)).2 = true
  apply tail_forward H 22 296 37831 1 286 pinnedParsed tree1Live00
    (tree1Tail000 ++ List.replicate 320 0) tree1Formed count
    tree1Slot_read (by omega) len padding
  rw [take]
  exact inPlace
#print axioms merged_tree1_of_recorded
end AspisRefine.Pinned
