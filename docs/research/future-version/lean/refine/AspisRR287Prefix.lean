import AspisRR285Replay
import AspisRR228View

/-! Occurrence-aware replay at a concrete campaign submission boundary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round287
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisRR.Round196 AspisRR.Round226 AspisRR.Round228

/-- Consuming the complete log before a selected submission leaves the selected
    verifier pass and all subsequent reads, preserving the full outcome. -/
theorem genNK_replay_before_submission {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        eval H (Round285.replay (pre.flatMap KBlk.log ++ L) (erase (genNK tape C D))) =
          (V ++ post.flatMap KBlk.log, (run H (genNK tape C D)).2.1) := by
  obtain ⟨bs, lg, _, _, _, _, _, _⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, ?_⟩
  intro pre post L V inp ok eq
  have full : (run H (genNK tape C D)).1 =
      (pre.flatMap KBlk.log ++ L) ++ (V ++ post.flatMap KBlk.log) := by
    rw [lg, eq]
    simp [KBlk.log, List.flatMap_append, List.append_assoc]
  have proj := run_projection H (genNK tape C D)
  have h := Round285.replay_prefix H (erase (genNK tape C D))
    (pre.flatMap KBlk.log ++ L) (V ++ post.flatMap KBlk.log) (by rw [← proj, full])
  rw [← proj] at h
  exact h

#print axioms genNK_replay_before_submission
end AspisRR.Round287
end
