import AspisRRSalt120View

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt121
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt120

/-- An oracle change outside the keys actually queried leaves the complete
submission evaluation unchanged, including the query-and-answer view. -/
theorem eval_eq_of_agree_on_view (Pr : Program Bytes State Input)
    (K L : Bytes → State)
    (agree : ∀ a, a ∈ (submissionView K Pr).map Prod.fst → K a = L a) :
    eval K Pr = eval L Pr := by
  revert agree
  induction Pr with
  | done i => intro _; rfl
  | ask a k ih =>
    intro agree
    have h : K a = L a := agree a (by simp [submissionView, eval])
    have tail : ∀ b, b ∈ (submissionView K (k (K a))).map Prod.fst → K b = L b := by
      intro b hb
      apply agree b
      simp only [submissionView, eval, List.map_cons, List.mem_cons]
      exact Or.inr hb
    have ht := ih (K a) tail
    rw [h] at ht
    simp only [eval, h, ht]

/-- In particular, the output and transcript are invariant under such a change. -/
theorem view_eq_of_agree_on_view (Pr : Program Bytes State Input)
    (K L : Bytes → State)
    (agree : ∀ a, a ∈ (submissionView K Pr).map Prod.fst → K a = L a) :
    submissionView K Pr = submissionView L Pr ∧ (eval K Pr).2 = (eval L Pr).2 := by
  have h := eval_eq_of_agree_on_view Pr K L agree
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

#print axioms eval_eq_of_agree_on_view
#print axioms view_eq_of_agree_on_view
end AspisRR.RoundSalt121
end
