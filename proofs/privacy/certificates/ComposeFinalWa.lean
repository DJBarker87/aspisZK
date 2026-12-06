import ComposeReplayXvr

noncomputable section
open Classical
open PTOP PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.ProtocolRecords
open PTOP.LateRowsPivot PTOP.CausalWitness20V PTOP.ComposeStopV PTOP.ComposeStop45P
open PTOP.EarlyRows PTOP.FoldCoset PTOP.TypedAssemblyPivot
open PTOP.SpecAttempt (Public)

#check PTOP.ComposeReplayX.compose_finalX
#check PTOP.CausalWitness20V.validClear
#check PTOP.ComposeStopV.CovPrefix37
#check PTOP.ComposeStop45P.poleTC45
#check PTOP.ComposeReadback47P.attemptLaw_env47
#check PTOP.ComposeReadback47P.publishing_enters47
#check PTOP.ComposeInstance42P.env_match42

namespace PTOP.ComposeFinalW
section Field
variable {F E A B Ch C : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  {n m nq : ℕ}
variable (pivot : Fin n → Bool) (base : Subfield F)
  (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq)

/-- The existing premise, displayed here for comparison. -/
def validClearW (clear : C → Prop) (W : C → Columns F n) : Prop :=
  ∀ i, clear i → specPassT pivot base aSource bSource (issued i) bTyped →
    boundaryValid pivot aSource bSource terminal (issued i) (W i)

/-- Validity is required only when both coverage and helper clearance hold. -/
def validCov (cov : Prop) (helperClear : C → Prop) (W : C → Columns F n) : Prop :=
  ∀ i, cov → helperClear i → specPassT pivot base aSource bSource (issued i) bTyped →
    boundaryValid pivot aSource bSource terminal (issued i) (W i)

/-- The existing premise implies the covered-clear premise. -/
theorem validCov_of_validClear (cov : Prop) (helperClear : C → Prop) (W : C → Columns F n)
    (valid : validClear pivot base aSource bSource terminal bTyped issued
      (fun i => ¬ (cov ∧ ¬ helperClear i)) W) :
    validCov pivot base aSource bSource terminal bTyped issued cov helperClear W := by
  intro i hc hh hp
  exact valid i (fun h => h.2 hh) hp

#print axioms validCov_of_validClear
end Field
end PTOP.ComposeFinalW
end
