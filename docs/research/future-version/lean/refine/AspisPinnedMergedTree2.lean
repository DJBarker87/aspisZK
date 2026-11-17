import AspisPinnedTree2Levels
import AspisPinnedTree2HashLeaves
import AspisPinnedTree2SlotBytes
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
attribute [local irreducible] tree2Tail000
/-- Complete unchanged merged slot for tree 2, conditional ONLY on finite
recorded agreement. Real SHA-256 agreement is MEASURED in F1B, not proved here.
This model result does not assert source refinement or full acceptance. -/
theorem merged_tree2_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (AspisOneTx.verifyMerged pinnedParsed pinnedQueries 2)).2 = true := by
  have count : nodeCount 18 (tree2Live00.map Prod.fst) = 244 := tree2NodeCount00
  have len : (tree2Tail000 ++ List.replicate 320 (0 : Fin 256)).length = 8128 := by
    rw [List.length_append, tree2Tail000_length, List.length_replicate]
  have padding : (tree2Tail000 ++ List.replicate 320 (0 : Fin 256)).drop 7808 = List.replicate 320 0 := by
    rw [← tree2Tail000_length, List.drop_left]
  have take : (tree2Tail000 ++ List.replicate 320 (0 : Fin 256)).take 7808 = tree2Tail000 := by
    rw [← tree2Tail000_length, List.take_left]
  have inPlace : (eval H (AspisOneTx.verifyInPlaceB 22 (committedRoot pinnedParsed 2) tree2Live00 tree2Tail000)).2 = true := by
    have guard : AspisOneTx.wellFormedB 22 (tree2Live00.map Prod.fst) ∧ tree2Tail000.length % 32 = 0 :=
      ⟨tree2Formed, by rw [tree2Tail000_length]⟩
    rw [AspisOneTx.verifyInPlaceB, ite_eq_left guard]
    simp only [eval_bind, tree2Levels00_of_recorded H h, committed2_root, eval, and_self, decide_true]
  simp only [AspisOneTx.verifyMerged, AspisOneTx.slotB, eval_bind, tree2HashLeaves_of_recorded H h]
  change (eval H (AspisOneTx.tailB 22 254 47303 pinnedParsed 2 tree2Live00)).2 = true
  apply tail_forward H 22 254 47303 2 244 pinnedParsed tree2Live00
    (tree2Tail000 ++ List.replicate 320 0) tree2Formed count
    tree2Slot_read (by omega) len padding
  rw [take]
  exact inPlace
#print axioms merged_tree2_of_recorded
end AspisRefine.Pinned
