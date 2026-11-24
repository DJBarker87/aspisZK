import AspisRRSalt94Consumer
import AspisRRSalt106Seeds

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt106
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt46
open AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- Every visit has a completed-stage entry: each call runs at least one attempt. -/
theorem stages_nonempty (D : R3Data) (tape : RTape) (K : Bytes → State)
    (v : Invocation SRun) : RoundSalt82.visitStages D tape K v ≠ [] := by
  have pos : 0 < 3 * nAttempts D tape v.history := by
    simp only [nAttempts]
    omega
  cases h : 3 * nAttempts D tape v.history with
  | zero => omega
  | succ k =>
    unfold RoundSalt82.visitStages
    rw [h]
    exact List.cons_ne_nil _ _

/-- At a selected visit the consumer and cache facts hold, and a stage exists. -/
theorem visit_stage_cache {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) :
    RoundSalt82.visitStages D tape K v ≠ [] ∧
    TableAgrees K v.history.table ∧
    RoundSalt55.WellFormedTree nodeC v.publicInput v.history v.call.privateRun := by
  exact ⟨stages_nonempty D tape K v, RoundSalt74.visit_agree nodeC D tape C dec K v hv,
    RoundSalt94.visit_wellFormedTree D tape C dec K v hv⟩

#print axioms stages_nonempty
#print axioms visit_stage_cache
end AspisRR.RoundSalt106
end
