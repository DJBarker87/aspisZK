import AspisRRSalt29Saved

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt29
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt25

/-- The captured tree log of each evaluated stage agrees with the oracle. -/
theorem stage_log_consistent (D : R3Data) (tape : RTape) (h : History)
    (H : Bytes → State) : ∀ (k : Nat) (y : Yc) (s : RoundSalt26.Stage),
    s ∈ RoundSalt27.stages (RoundSalt28.step D tape h) H k y →
    ∀ e ∈ s.log, e.2 = H e.1 := by
  intro k
  induction k with
  | zero => intro y s hs; simp only [RoundSalt27.stages, List.not_mem_nil] at hs
  | succ k ih =>
    intro y s hs
    simp only [RoundSalt27.stages, List.mem_cons] at hs
    rcases hs with hs | hs
    · subst s
      simp only [RoundSalt28.step, eval_bind, Round87.capture_eval, eval]
      exact FS.eval_consistent H _
    · exact ih _ _ hs

#print axioms stage_log_consistent
end AspisRR.RoundSalt29
end
