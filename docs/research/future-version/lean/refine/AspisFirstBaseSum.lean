import AspisFirstBaseAlgebra
import AspisFirstBaseTight

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Coordinatewise finite sums in the unchanged two-level quadratic tower. -/
theorem first_quartet_sum {I : Type} (s : Finset I) (v : I → Fin 4 → M31Exact) :
    (⟨⟨∑ i ∈ s, v i 0,∑ i ∈ s, v i 1⟩,⟨∑ i ∈ s, v i 2,∑ i ∈ s, v i 3⟩⟩ : QM31Exact) =
      ∑ i ∈ s, (⟨⟨v i 0,v i 1⟩,⟨v i 2,v i 3⟩⟩ : QM31Exact) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    rfl

/-- Full tight-base source output as a sum of actual QM31 products of its
circle coefficients and signed physical byte values. No output invariant or
model word equality is assumed. -/
theorem first_base_sum_refines
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (circle : Slice (Array aspis_core.field.QM31 4#usize))
    (out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc : ∀ j : Fin 22, ∀ k : Fin 4, CanonQM31 ((circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp)))
    (accepted : aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight openings circle = Result.ok (.Ok out)) :
    out.val.length = 26 ∧ ∀ a : Fin 26, ∀ b : Fin 4,
      CanonQM31 (firstBaseOutputAt out a b) ∧
      absQM31 (firstBaseOutputAt out a b) =
        ∑ j : Fin 22,
          let q := firstQuery480 openings j (first_base_window_bound openings hlen j)
          absQM31 ((circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[b.val]'(by simp))*
            firstBase (firstSigned ((firstBaseLaneWord q a 0).val : M31Exact)
              ((firstBaseLaneWord q a 1).val : M31Exact) ((firstBaseLaneWord q a 2).val : M31Exact)
              ((firstBaseLaneWord q a 3).val : M31Exact) b) := by
  obtain ⟨lo,hout⟩ := first_base_tight_refines reserve openings circle out hlen hcircle scan cc accepted
  refine ⟨lo,?_⟩
  intro a b
  refine ⟨(hout a b).1,?_⟩
  rw [(hout a b).2,first_quartet_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [firstBaseTerm,j.isLt,_root_.dite_true]
  exact first_base_term_algebra _ _ (scan j) a b

#print axioms first_quartet_sum
#print axioms first_base_sum_refines
end AspisRefine
