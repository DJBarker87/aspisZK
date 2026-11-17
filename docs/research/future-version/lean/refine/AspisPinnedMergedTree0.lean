import AspisPinnedTree0Levels
import AspisPinnedTree0HashLeaves
import AspisPinnedTree0SlotBytes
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
attribute [local irreducible] tree0Tail000
/-- Complete unchanged merged slot for tree 0, conditional ONLY on finite
recorded agreement. Real SHA-256 agreement is MEASURED in F1B, not proved here.
This model result does not assert source refinement or full acceptance. -/
theorem merged_tree0_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (AspisOneTx.verifyMerged pinnedParsed pinnedQueries 0)).2 = true := by
  have count : nodeCount 18 (tree0Live00.map Prod.fst) = 286 := tree0NodeCount00
  have len : (tree0Tail000 ++ List.replicate 320 (0 : Fin 256)).length = 9472 := by
    rw [List.length_append, tree0Tail000_length, List.length_replicate]
  have padding : (tree0Tail000 ++ List.replicate 320 (0 : Fin 256)).drop 9152 = List.replicate 320 0 := by
    rw [← tree0Tail000_length, List.drop_left]
  have take : (tree0Tail000 ++ List.replicate 320 (0 : Fin 256)).take 9152 = tree0Tail000 := by
    rw [← tree0Tail000_length, List.take_left]
  have inPlace : (eval H (AspisOneTx.verifyInPlaceB 22 (committedRoot pinnedParsed 0) tree0Live00 tree0Tail000)).2 = true := by
    have guard : AspisOneTx.wellFormedB 22 (tree0Live00.map Prod.fst) ∧ tree0Tail000.length % 32 = 0 :=
      ⟨tree0Formed, by rw [tree0Tail000_length]⟩
    rw [AspisOneTx.verifyInPlaceB, ite_eq_left guard]
    simp only [eval_bind, tree0Levels00_of_recorded H h, committed0_root, eval, and_self, decide_true]
  simp only [AspisOneTx.verifyMerged, AspisOneTx.slotB, eval_bind, tree0HashLeaves_of_recorded H h]
  change (eval H (AspisOneTx.tailB 22 296 28359 pinnedParsed 0 tree0Live00)).2 = true
  apply tail_forward H 22 296 28359 0 286 pinnedParsed tree0Live00
    (tree0Tail000 ++ List.replicate 320 0) tree0Formed count
    tree0Slot_read (by omega) len padding
  rw [take]
  exact inPlace
#print axioms merged_tree0_of_recorded
end AspisRefine.Pinned
