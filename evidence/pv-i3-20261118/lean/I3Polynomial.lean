import I3RootLoop
import Mathlib.LinearAlgebra.Lagrange
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def mpoly (b : Array aspis_core.field.M31 28#usize) : Polynomial M31Exact :=
  ∑ i : Fin 28, Polynomial.monomial i.val (absM31 b[i.val]!)

theorem nodes_distinct : Function.Injective (fun i : Fin 28 => (i.val : M31Exact)) := by
  intro i j hij
  apply Fin.ext
  have he := congrArg ZMod.val hij
  have hi : i.val < 2147483647 := by omega
  have hj : j.val < 2147483647 := by omega
  simpa only [M31Exact, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using he

theorem denominator_nonzero (i : Fin 28) :
    (∏ j ∈ (Finset.univ : Finset (Fin 28)).erase i, ((i.val : M31Exact) - j.val)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro he
  have hji := nodes_distinct he
  exact (Finset.mem_erase.mp hj).1 hji.symm

theorem mpoly_coeff_lt (b : Array aspis_core.field.M31 28#usize)
    (j : Nat) (hj : j<28) : (mpoly b).coeff j = absM31 b[j]! := by
  classical
  unfold mpoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin 28)]
  · simp only [Polynomial.coeff_monomial, ↓reduceIte]
  · intro i _ hi
    have hn : i.val ≠ j := by intro he; exact hi (Fin.ext he)
    simp only [Polynomial.coeff_monomial, ite_eq_right hn]
  · simp

theorem mpoly_coeff_ge (b : Array aspis_core.field.M31 28#usize)
    (j : Nat) (hj : 28≤j) : (mpoly b).coeff j = 0 := by
  classical
  unfold mpoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hn : i.val ≠ j := by omega
  simp only [Polynomial.coeff_monomial, ite_eq_right hn]

#print axioms nodes_distinct
#print axioms denominator_nonzero
#print axioms mpoly_coeff_lt
#print axioms mpoly_coeff_ge
end I3
