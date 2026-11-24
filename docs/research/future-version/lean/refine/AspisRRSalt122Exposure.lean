import AspisRRSalt121View
import AspisRRSalt108Bridge
import AspisRRSalt96Presampling

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt122
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt46
open AspisRR.RoundSalt74 AspisRR.RoundSalt120

/-- Any chosen address can be queried by a submission in the one-call game,
while the installed terminal experiment still contains an honest visit. -/
theorem one_call_queries_address (D : R3Data) (tape : RTape)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (address : Bytes) (input : Input) :
    let Pr : Program Bytes State Input := .ask address (fun _ => .done input)
    address ∈ (submissionView K Pr).map Prod.fst ∧
    K address ∈ (submissionView K Pr).map Prod.snd ∧
    (run K (genI nodeC D tape (RoundSalt107.campaign Pr) dec)).2.2.2 ≠ [] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [submissionView, eval]
  · simp [submissionView, eval]
  · rw [RoundSalt108.installed_game]
    exact RoundSalt107.terminal_has_visit D tape dec K _

#print axioms one_call_queries_address
end AspisRR.RoundSalt122
end
