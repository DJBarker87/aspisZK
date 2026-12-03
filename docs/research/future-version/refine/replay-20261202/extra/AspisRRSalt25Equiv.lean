import AspisRRSalt25Run

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt25
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11

theorem callCodeR3S_reply (D : R3Data) (tape : RTape) (s : Fin 1) (x : Public) (h : History) :
    bind (callCodeR3S D tape s x h) (fun r => .done r.reply) =
    bind (callCodeR3 D tape s x h) (fun r => .done r.reply) := by
  exact chainS_reply D tape x h _ _ _

/-- The complete public query program, including adaptive continuations, is unchanged. -/
theorem genR3S_erasure {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    erase (genR3S D tape C dec) = erase (genR3 D tape C dec) := by
  unfold genR3S genR3
  rw [erase_experiment, erase_experiment, erase_game, erase_game]
  have eq : (fun s x h => bind (callCodeR3S D tape s x h) (fun r => .done r.reply)) =
      (fun s x h => bind (callCodeR3 D tape s x h) (fun r => .done r.reply)) := by
    funext s x h
    exact callCodeR3S_reply D tape s x h
  rw [eq]

/-- Both complete runs have the same oracle log and public output. -/
theorem genR3S_log_output {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ((run H (genR3S D tape C dec)).1, (run H (genR3S D tape C dec)).2.1) =
    ((run H (genR3 D tape C dec)).1, (run H (genR3 D tape C dec)).2.1) := by
  rw [run_projection, run_projection, genR3S_erasure]

#print axioms callCodeR3S_reply
#print axioms genR3S_erasure
#print axioms genR3S_log_output
end AspisRR.RoundSalt25
end
