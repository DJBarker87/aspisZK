import AspisRRSalt30Coverage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt30
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt25

/-- Every leaf address in an evaluated stage is present in its captured tree log. -/
theorem stage_address_covered (D : R3Data) (tape : RTape) (h : History)
    (H : Bytes → State) : ∀ (k : Nat) (y : Yc) (s : RoundSalt26.Stage),
    s ∈ RoundSalt27.stages (RoundSalt28.step D tape h) H k y →
    ∀ u < 262144, (addrC D tape h h.replies.length s.y s.challenge u,
      H (addrC D tape h h.replies.length s.y s.challenge u)) ∈ s.log := by
  intro k
  induction k with
  | zero => intro y s hs; simp only [RoundSalt27.stages, List.not_mem_nil] at hs
  | succ k ih =>
    intro y s hs u hu
    simp only [RoundSalt27.stages, List.mem_cons] at hs
    rcases hs with hs | hs
    · subst s
      simp only [RoundSalt28.step, eval_bind, Round87.capture_eval, eval]
      apply tree_leaf_issued
      change u ∈ (Round176.HashTree.perfect 18 0).leaves
      apply Round180.perfect_leaf_mem 18 0 u <;> norm_num at * <;> omega
    · exact ih _ _ hs u hu

#print axioms stage_address_covered
end AspisRR.RoundSalt30
end
