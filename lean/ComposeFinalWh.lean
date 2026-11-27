import ComposeFinalWg
noncomputable section
open Classical
open PTOP PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.ProtocolRecords
open PTOP.LateRowsPivot PTOP.CausalWitness20V PTOP.EarlyRows PTOP.FoldCoset
open PTOP.SpecAttempt (Public)
namespace PTOP.ComposeCoveredW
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

/-- ADDED coverage allows the existing clear guard to use covered-clear validity. -/
theorem validClear_of_validCovW (cov : Prop) (helperClear : C → Prop) (W : C → Columns F n)
    (covered_added : cov)
    (valid : PTOP.ComposeFinalW.validCov pivot base aSource bSource terminal bTyped issued cov helperClear W) :
    validClear pivot base aSource bSource terminal bTyped issued
      (fun i => ¬ (cov ∧ ¬ helperClear i)) W := by
  intro i hc hp
  have hclear : helperClear i := by
    by_contra h
    exact hc ⟨covered_added, h⟩
  exact valid i covered_added hclear hp

#print axioms validClear_of_validCovW
end Field
end PTOP.ComposeCoveredW
end
