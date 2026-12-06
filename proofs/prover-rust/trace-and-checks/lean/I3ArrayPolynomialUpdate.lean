import I3MorePolynomialOperations
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def updatePolynomial (p : Nat → Polynomial QM31Exact) (idx : Nat) (value : Polynomial QM31Exact) (j : Nat) :=
  if j=idx then value else p j

theorem updatePolynomial_degree (p : Nat → Polynomial QM31Exact) (idx : Nat) (value : Polynomial QM31Exact) (j d : Nat)
    (hp : (p j).natDegree ≤ d) (hv : value.natDegree ≤ d) :
    (updatePolynomial p idx value j).natDegree ≤ d := by
  unfold updatePolynomial
  split_ifs <;> assumption

theorem array_update_polynomial {n : Usize} (input out : Array aspis_core.field.QM31 n)
    (idx : Usize) (hi : idx.val < n.val) (value : aspis_core.field.QM31)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (cv : CanonQM31 value)
    (p : Nat → Polynomial QM31Exact) (pv : Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < n.val → (p j).eval x=absQM31 input[j]!) (ev : pv.eval x=absQM31 value)
    (success : Array.update input idx value=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < n.val →
      (updatePolynomial p idx.val pv j).eval x=absQM31 out[j]! := by
  refine ⟨array_update_predicate CanonQM31 input out idx value ci cv success,?_⟩
  intro j hj
  unfold updatePolynomial
  by_cases he : j=idx.val
  · rw [if_pos he,he,I2.update_read_written input out idx value
      (by simpa only [Array.length,Array.property] using hi) success]
    exact ev
  · rw [if_neg he,I2.update_read_frame input out idx value j (Ne.symm he) success]
    exact ep j hj

#print axioms array_update_polynomial
#print axioms updatePolynomial_degree
end I3
