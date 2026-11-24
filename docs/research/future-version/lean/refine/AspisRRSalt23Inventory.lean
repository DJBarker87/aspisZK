import AspisRRSalt22Presampling

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt23
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3
open AspisRR.RoundSalt11 AspisRR.RoundSalt16

/-- The value-level chain returns no private provenance events. -/
theorem chain_private_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) : ∀ (k : Nat) (y : Yc),
    (eval K (chainProg D.tag TT3 (midC D h.replies.length)
      (addrC D tape h h.replies.length) updC (finC D tape x h) k y)).2.privateRun.events = [] := by
  intro k
  induction k with
  | zero => intro y; rfl
  | succ k ih =>
    intro y
    simp only [chainProg, eval_bind, Round87.capture_eval]
    exact ih _

#print axioms chain_private_events
end AspisRR.RoundSalt23
end
