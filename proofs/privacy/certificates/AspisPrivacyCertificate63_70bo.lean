import AspisPrivacyCertificate63_70bn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeInstance44P PTOP.ComposeReadback49cP PTOP.ComposeArithmetic27P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Every bounded C1 coordinate has its exact original address and answer
at a publishing stage. This uses the compiled C1 slot supplier and the
symbolic ordinal inverse; no tree numeral is normalized. -/
theorem stage_c1_coordinate_slot70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub)
    (l idx : Nat) (level_added : l ≤ 18) (index_added : idx < PModel.width 18 l) :
    (sourceTranscript36s H s k target).1[PModel.offset 18 l+idx]? = some
      (nativeTreeAddress36s s.publicInput H
        (input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready) .c1 l idx,
      PModel.foldRow s.publicInput H
        (input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready) l idx) := by
  obtain ⟨m,mb,j,jb,equal_added,slot_added⟩ := c1_slot44 H s k target pub stage_added
    (PModel.offset 18 l+idx) (offset_lt49 l idx level_added index_added)
  obtain ⟨rfl,rfl⟩ := forest_ordinal_key36s 18 l m idx j index_added jb equal_added
  exact slot_added

#print axioms stage_c1_coordinate_slot70
end PTOP.AspisPrivacyCertificate62
