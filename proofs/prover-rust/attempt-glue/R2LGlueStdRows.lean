import PartialCellLawsS7
import R2LAttemptCGuardEligible

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L.C
attribute [local instance] Classical.propDecidable

/-!
# Derivation of `StdPairEqUsize` and `StdIteratorAnyRangeUsize` from Owner-Adopted Rows

Derives the two guard-eligibility standard-library contracts from the rows adopted by the owner
on 1 December 2026 (`OWNER-ROWS-S7.md`, compiled in `PartialCellLawsS7`):
- `AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver`
- `AspisContracts.CoreIteratorAny.rangeUsizeProver`
-/

/-- `StdPairEqUsize` is definitionally equal to the owner-adopted 1 December 2026 row
`AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver`. -/
theorem stdPairEqUsize_of_adopted
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver) :
    StdPairEqUsize := pairEq

/-- `StdIteratorAnyRangeUsize` follows directly from the owner-adopted 1 December 2026 row
`AspisContracts.CoreIteratorAny.rangeUsizeProver`. -/
theorem stdIteratorAnyRangeUsize_of_adopted
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) :
    StdIteratorAnyRangeUsize := by
  intro F inst s e f p hle hcall
  let pred : Nat → Bool := fun n => decide (∃ i : Usize, i.val = n ∧ p i = true)
  have hpred_eq : ∀ i : Usize, pred i.val = p i := by
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [pred, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hpj⟩
      have hji : j = i := UScalar.eq_of_val_eq hj
      simpa [hji] using hpj
    · intro hpi
      exact ⟨i, rfl, hpi⟩
  have hcall' : ∀ i : Usize, s.val ≤ i.val → i.val < e.val →
      inst.call_mut f i = ok (pred i.val, f) := by
    intro i hs he
    rw [hpred_eq i]
    exact hcall i hs he
  obtain ⟨next, hnext⟩ := anyR inst f s e pred hcall'
  refine ⟨next, ?_⟩
  rw [hnext]
  congr 2
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨n, hn_mem, hn_pred⟩
    rw [List.mem_range'] at hn_mem
    rcases hn_mem with ⟨k, hk, rfl⟩
    simp only [pred, decide_eq_true_eq] at hn_pred
    rcases hn_pred with ⟨i, hi_val, hpi⟩
    exact ⟨i, by omega, by omega, hpi⟩
  · rintro ⟨i, hs, he, hpi⟩
    refine ⟨i.val, ?_, ?_⟩
    · rw [List.mem_range']
      exact ⟨i.val - s.val, by omega, by omega⟩
    · simp only [pred, decide_eq_true_eq]
      exact ⟨i, rfl, hpi⟩

#print axioms stdPairEqUsize_of_adopted
#print axioms stdIteratorAnyRangeUsize_of_adopted

end PTOP.R2L.Glue
