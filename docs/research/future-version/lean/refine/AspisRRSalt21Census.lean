import AspisRRSalt16Len

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt21
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round191 AspisRR.RoundSalt3
open AspisRR.RoundSalt11 AspisRR.RoundSalt16

/-- A call makes at most three tree traversals and one challenge read per attempt. -/
theorem call_code_attempt_census (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) :
    (eval K (callCodeR3 D tape 0 x h)).1.length ≤
      (3 * nAttempts D tape h) * 524287 + nAttempts D tape h := by
  have hc := eval_chainC_length D tape x h K (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩
  unfold callCodeR3
  simp only [Nat.zero_add, Nat.zero_div, Nat.sub_zero] at hc
  have hd : 3 * nAttempts D tape h / 3 = nAttempts D tape h := by omega
  rw [hd] at hc
  exact hc

#print axioms call_code_attempt_census
end AspisRR.RoundSalt21
end
