import BinaryEnumeration42b
import DegreeAssembly42c

noncomputable section
namespace PTOP.Satisfier
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- Finite Boolean aggregation of line polynomials, performed symbolically.
No concrete suffix, field value, or recurrence cell is reduced. -/
theorem degree_from_lines {K : Type} [Field K] (n : Nat) (alpha : Fin n → K)
    (O : List K → K)
    (lines : ∀ pre suffix : List K, pre.length + 1 + suffix.length = n →
      ∃ p : Polynomial K, p.natDegree ≤ 27 ∧ ∀ x, p.eval x = O (pre ++ x :: suffix)) :
    Degree27 n alpha O := by
  classical
  apply I3.degree27_of_fin42 n alpha O
  intro r
  let pre := List.ofFn (fun i : Fin r.val => alpha ⟨i.val,Nat.lt_trans i.isLt r.isLt⟩)
  let rest := n-1-r.val
  have shape (a : Nat) : pre.length + 1 + (I3.bitList42 (F := K) rest a).length = n := by
    simp only [pre,rest,I3.bitList42,List.length_ofFn]
    omega
  let term : Nat → Polynomial K := fun a => (lines pre (I3.bitList42 rest a) (shape a)).choose
  have term_degree (a : Nat) : (term a).natDegree ≤ 27 :=
    (lines pre (I3.bitList42 rest a) (shape a)).choose_spec.1
  have term_eval (a : Nat) (x : K) :
      (term a).eval x = O (pre ++ x :: I3.bitList42 rest a) :=
    (lines pre (I3.bitList42 rest a) (shape a)).choose_spec.2 x
  refine ⟨∑ a ∈ Finset.range (2^rest), term a, ?_, ?_⟩
  · exact Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ _
      (fun a _ => term_degree a))
  · intro x
    simp only [Polynomial.eval_finsetSum, term_eval]
    exact I3.sum_bitList42 rest (fun suffix => O (pre ++ x :: suffix))


#print axioms degree_from_lines
end PTOP.Satisfier
end
