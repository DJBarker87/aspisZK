import ComposeFinalWr
import ComposeFinalWn

noncomputable section
open Classical
open PTOP PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.ProtocolRecords
open PTOP.LateRowsPivot PTOP.CausalWitness20V PTOP.ComposeStopV
open PTOP.EarlyRows PTOP.FoldCoset PTOP.ComposeInstance44P
open PTOP.ComposeFactor37P PVSim.Causal PVSim.Prelude
open PTOP.SpecAttempt (Public)
namespace PTOP.ComposeFinalW

/-- ADDED no-coverage premise excludes first-attempt material entry under the precheck. -/
theorem no_cover_noEnterW {C D : Type} (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) (no_cover_added : ¬ CovPrefix37 s store) :
    ¬ EntersMaterial44 s store := by
  intro enters
  exact no_cover_added (PTOP.ComposePathW.enter_coverW s store precheck_added enters)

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

theorem validCov_no_coverW (cov : Prop) (helperClear : C → Prop) (W : C → Columns F n)
    (no_cover_added : ¬ cov) :
    validCov pivot base aSource bSource terminal bTyped issued cov helperClear W := by
  intro i hc
  exact (no_cover_added hc).elim

theorem old_validClear_no_coverW (cov : Prop) (helperClear : C → Prop) (W : C → Columns F n)
    (no_cover_added : ¬ cov)
    (valid : validClear pivot base aSource bSource terminal bTyped issued
      (fun i => ¬ (cov ∧ ¬ helperClear i)) W) :
    ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
      boundaryValid pivot aSource bSource terminal (issued i) (W i) := by
  intro i hp
  exact valid i (fun h => no_cover_added h.1) hp

#print axioms no_cover_noEnterW
#print axioms validCov_no_coverW
#print axioms old_validClear_no_coverW
end Field
end PTOP.ComposeFinalW
end
