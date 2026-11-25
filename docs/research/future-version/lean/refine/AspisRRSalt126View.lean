import AspisRRSalt121View
import AspisRRSalt18Score

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt126
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt16 AspisRR.RoundSalt17
open AspisRR.RoundSalt120

/-- Resampling one installed coordinate preserves a fixed submission's view
when its derivation address is absent from that view. -/
theorem installed_submission_invariant {n : Nat} (D : R3Data)
    (seeds : Fin (8*n) → NZ) (distinct : Function.Injective seeds)
    (values values' : Fin (Fintype.card (DerivIndex n)) → State)
    (i : Fin (Fintype.card (DerivIndex n)))
    (same : ∀ j, j ≠ i → values j = values' j)
    (H : Bytes → State) (Pr : Program Bytes State Input)
    (unread : derivAddress D seeds i ∉
      (submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).map Prod.fst) :
    submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr =
      submissionView (complete (Round102.install (derivAddress D seeds) values' emptyTable) H) Pr ∧
    (eval (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).2 =
      (eval (complete (Round102.install (derivAddress D seeds) values' emptyTable) H) Pr).2 := by
  have inj : Function.Injective (derivAddress D seeds) :=
    (inj_derivAll D seeds distinct).comp (Fintype.equivFin (DerivIndex n)).symm.injective
  apply RoundSalt121.view_eq_of_agree_on_view
  intro a ha
  by_cases h : ∃ j, derivAddress D seeds j = a
  · obtain ⟨j, rfl⟩ := h
    have hji : j ≠ i := by
      intro eq
      subst j
      exact unread ha
    rw [complete_cached _ H _ _ (Round102.install_at _ inj values emptyTable j),
      complete_cached _ H _ _ (Round102.install_at _ inj values' emptyTable j), same j hji]
  · have outside : ∀ j, derivAddress D seeds j ≠ a := by
      intro j eq
      exact h ⟨j,eq⟩
    simp only [complete, Round102.install_outside _ _ _ _ outside]

#print axioms installed_submission_invariant
end AspisRR.RoundSalt126
end
