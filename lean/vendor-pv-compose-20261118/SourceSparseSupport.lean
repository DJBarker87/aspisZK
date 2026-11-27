import SourceRawFactorEvaluation
import Mathlib.Algebra.BigOperators.Finprod

namespace PVSim.SourceGuard

/-- Boolean-coordinate weight before selecting the sparse suffix. -/
def booleanEvaluationWeight {Q : Type} [CommRing Q] {n : Nat}
    (point : Fin n → Q) (bits : Fin n → Bool) : Q :=
  ∏ i, if bits i then point i else 1-point i

/-- A mismatched Boolean suffix supplies an explicit zero factor. -/
theorem boolean_weight_zero_off_support {Q : Type} [CommRing Q] {n : Nat}
    (point : Fin n → Q) (bits fixed : Fin n → Bool) (suffix : Finset (Fin n))
    (hbool : ∀ i ∈ suffix, point i = if fixed i then 1 else 0)
    (hoff : ¬ ∀ i ∈ suffix, bits i = fixed i) :
    booleanEvaluationWeight point bits = 0 := by
  classical
  push Not at hoff
  obtain ⟨i,hi,hbit⟩ := hoff
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hp := hbool i hi
  cases hb : bits i <;> cases hf : fixed i <;> simp_all

/-- Only supported rows contribute; no enumeration of the dense row set. -/
theorem boolean_weight_sum_supported {Q : Type} [CommRing Q] {n : Nat}
    (point : Fin n → Q) (fixed : Fin n → Bool) (suffix : Finset (Fin n))
    (hbool : ∀ i ∈ suffix, point i = if fixed i then 1 else 0)
    (column : (Fin n → Bool) → Q) :
    (∑ bits, column bits * booleanEvaluationWeight point bits) =
      ∑ bits ∈ Finset.univ.filter (fun bits => ∀ i ∈ suffix, bits i = fixed i),
        column bits * booleanEvaluationWeight point bits := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro bits _ hoff
  have hn : ¬ ∀ i ∈ suffix, bits i = fixed i := by
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hoff
  rw [boolean_weight_zero_off_support point bits fixed suffix hbool hn,mul_zero]

/-- On support every suffix factor is one, so dropping it is exact. -/
theorem boolean_weight_on_support {Q : Type} [CommRing Q] {n : Nat}
    (point : Fin n → Q) (bits fixed : Fin n → Bool) (suffix : Finset (Fin n))
    (hbool : ∀ i ∈ suffix, point i = if fixed i then 1 else 0)
    (hon : ∀ i ∈ suffix, bits i = fixed i) :
    booleanEvaluationWeight point bits =
      ∏ i ∈ Finset.univ \ suffix, if bits i then point i else 1-point i := by
  classical
  unfold booleanEvaluationWeight
  symm
  apply Finset.prod_subset (Finset.sdiff_subset)
  intro i _ hi
  have his : i ∈ suffix := by simpa using hi
  have hb := hon i his
  have hp := hbool i his
  cases h : fixed i <;> simp_all

#print axioms boolean_weight_zero_off_support
#print axioms boolean_weight_sum_supported
#print axioms boolean_weight_on_support
end PVSim.SourceGuard
