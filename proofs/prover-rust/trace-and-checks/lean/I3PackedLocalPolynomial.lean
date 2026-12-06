import I3PackedLocalReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem externalMatrixRow_eval (r : Nat) (a b c d : Polynomial QM31Exact) (x : QM31Exact) :
    (externalMatrixRow r a b c d).eval x=externalMatrixRow r (a.eval x) (b.eval x) (c.eval x) (d.eval x) := by
  unfold externalMatrixRow
  split <;> simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]

def packedLocalPolynomial (p : Nat → Polynomial QM31Exact) :=
  towerPackPolynomial (fun r => externalMatrixRow r (p 0) (p 1) (p 2) (p 3)) 0

theorem packedLocalPolynomial_degree (p : Nat → Polynomial QM31Exact) (d : Nat)
    (hp : ∀ i, i<4 → (p i).natDegree≤d) : (packedLocalPolynomial p).natDegree≤d := by
  apply towerPackPolynomial_degree
  intro i hi
  simpa only [zero_add] using externalMatrixRow_degree i _ _ _ _ d (hp 0 (by decide)) (hp 1 (by decide)) (hp 2 (by decide)) (hp 3 (by decide))

theorem external_local_packed_polynomial (mapRow : StdArrayMapExtensionLimbs19)
    (input : Array aspis_core.field.QM31 4#usize) (out : aspis_core.field.QM31)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<4 → (p i).eval x=absQM31 input[i]!)
    (success : aspis_statement.state_only_poseidon.external_local_packed input=ok out) :
    CanonQM31 out ∧ absQM31 out=(packedLocalPolynomial p).eval x := by
  obtain ⟨co,eo⟩ := external_local_packed_readback mapRow input out ci success
  refine ⟨co,?_⟩
  rw [eo]
  unfold packedLocalExact packedLocalPolynomial
  rw [towerPackPolynomial_eval]
  simp only [externalMatrixRow_eval,ep 0 (by decide),ep 1 (by decide),ep 2 (by decide),ep 3 (by decide)]

#print axioms externalMatrixRow_eval
#print axioms packedLocalPolynomial_degree
#print axioms external_local_packed_polynomial
end I3
