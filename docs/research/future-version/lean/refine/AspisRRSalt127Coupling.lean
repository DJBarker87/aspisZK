import AspisRRSalt126View

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt127
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt16 AspisRR.RoundSalt17
open AspisRR.RoundSalt120

/-- Fixed-submission part of the coupling. The two leaf addresses are branch
conditions on the actual view, not restrictions on the submission program. -/
theorem installed_swap_submission {n : Nat} (D : R3Data)
    (seeds : Fin (8*n) → NZ) (distinct : Function.Injective seeds)
    (values values' : Fin (Fintype.card (DerivIndex n)) → State)
    (i : Fin (Fintype.card (DerivIndex n)))
    (same : ∀ j, j ≠ i → values j = values' j)
    (H : Bytes → State) (Pr : Program Bytes State Input) (a b : Bytes)
    (unread : derivAddress D seeds i ∉
      (submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).map Prod.fst)
    (unreadA : a ∉
      (submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).map Prod.fst)
    (unreadB : b ∉
      (submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).map Prod.fst) :
    submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr =
      submissionView (complete (Round102.install (derivAddress D seeds) values' emptyTable)
        (H ∘ Equiv.swap a b)) Pr ∧
    (eval (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).2 =
      (eval (complete (Round102.install (derivAddress D seeds) values' emptyTable)
        (H ∘ Equiv.swap a b)) Pr).2 := by
  have first := RoundSalt126.installed_submission_invariant D seeds distinct values values' i same H Pr unread
  have second := RoundSalt121.view_eq_of_agree_on_view Pr
    (complete (Round102.install (derivAddress D seeds) values' emptyTable) H)
    (complete (Round102.install (derivAddress D seeds) values' emptyTable) (H ∘ Equiv.swap a b)) (by
      intro x hx
      have hx' : x ∈ (submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).map Prod.fst := by rw [first.1]; exact hx
      have hxa : x ≠ a := by intro h; subst x; exact unreadA hx'
      have hxb : x ≠ b := by intro h; subst x; exact unreadB hx'
      simp [complete, Equiv.swap_apply_def, hxa, hxb, Function.comp_def])
  exact ⟨first.1.trans second.1, first.2.trans second.2⟩

#print axioms installed_swap_submission
end AspisRR.RoundSalt127
end
