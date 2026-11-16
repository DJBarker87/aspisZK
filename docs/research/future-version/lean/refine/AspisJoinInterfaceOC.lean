import AspisJoinInterface
import AspisCollisionConsistency

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD
open AspisAcceptance (EW KQ Rounds)
open RawCutTranscriptRun (ErasedPrefix)
open RecordedBinaryExperimentBin (SourceInputs)
attribute [local instance] Classical.propDecidable

/-- First-fold refinement off the all-three-tree duplicate-leaf collision event.
This covers C1 base/tail, C2 extension lanes, and the tree-2 RHS accumulator. -/
def FirstFoldEndpointOC (H : Bytes → State) (parsed : Parsed)
    (openings : Slice U8) (p : verifier.Prepared) (g : G)
    (geometry : verifier.QueryGeometry) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (rho : KQ) : Prop :=
  ¬ Collision.LeafDupColl H parsed q →
  FirstFoldEndpoint openings p g geometry d q rho

/-- Second-fold refinement under the same all-three-tree off-collision premise. -/
def SecondFoldEndpointOC (H : Bytes → State) (parsed : Parsed) (openings : Slice U8)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (alpha : Array E 2#usize) (g : G) (geometry : verifier.QueryGeometry)
    (hook : verifier.candidate.one_tx.Hook) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (modelRho : KQ) : Prop :=
  ¬ Collision.LeafDupColl H parsed q →
  SecondFoldEndpoint openings queries rho alpha g geometry hook d q modelRho

/-- Authenticated first-fold guard. The OC family is retained for the historical
record; composition uses this family with model authentication success. -/
def FirstFoldEndpointOCA (H : Bytes → State) (parsed : Parsed)
    (openings : Slice U8) (p : verifier.Prepared) (g : G)
    (geometry : verifier.QueryGeometry) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (rho : KQ) : Prop :=
  (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true →
  ¬ Collision.LeafDupColl H parsed q →
  FirstFoldEndpoint openings p g geometry d q rho

/-- Authenticated second-fold guard, with the same unchanged collision event. -/
def SecondFoldEndpointOCA (H : Bytes → State) (parsed : Parsed) (openings : Slice U8)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (alpha : Array E 2#usize) (g : G) (geometry : verifier.QueryGeometry)
    (hook : verifier.candidate.one_tx.Hook) (d : Relation.ModelData)
    (q : Fin 22 → Fin 262144) (modelRho : KQ) : Prop :=
  (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true →
  ¬ Collision.LeafDupColl H parsed q →
  SecondFoldEndpoint openings queries rho alpha g geometry hook d q modelRho

/-- Successful authentication supplies payload consistency off the three-tree event. -/
theorem second_payload_consistent (H : Bytes → State) (stored : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed stored = some parsed) (q : Fin 22 → Fin 262144)
    (hm : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true)
    (clean : ¬ Collision.LeafDupColl H parsed q) :
    ∀ i j : Fin 22, (q i).val / 4 = (q j).val / 4 →
      OraclePortPackedChoiceC4.payload parsed 2 i.val =
        OraclePortPackedChoiceC4.payload parsed 2 j.val := by
  intro i j same
  apply Collision.merged_duplicate_payload H stored parsed hp q ⟨2, by omega⟩ i j
    (AspisOneTx.short_accepted H _ hm _ (AspisOneTx.merged_member parsed q 2 (by omega))) clean
  simpa [OraclePortSelectedDraft.index, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using same

#print axioms second_payload_consistent
end AspisRefine.Join
end
