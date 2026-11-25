import I3PoseidonFullPowerLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def fullRoundPolynomial (state constants : Nat → Polynomial QM31Exact) (j : Nat) : Polynomial QM31Exact :=
  poseidonExternal (fun i => (state i+constants i)^5) j

theorem fullRoundPolynomial_degree (state constants : Nat → Polynomial QM31Exact) (j d : Nat)
    (hj : j<16) (hs : ∀ i, i<16 → (state i).natDegree≤d)
    (hc : ∀ i, i<16 → (constants i).natDegree≤d) :
    (fullRoundPolynomial state constants j).natDegree≤5*d := by
  apply poseidonExternal_degree _ j (5*d) hj
  intro i hi
  apply Polynomial.natDegree_pow_le.trans
  exact Nat.mul_le_mul_left 5 ((Polynomial.natDegree_add_le _ _).trans (max_le (hs i hi) (hc i hi)))

theorem full_round_polynomial (platform : I1.PlatformWord64) (mapRow : StdArrayMapExtensionLimbs19)
    (initial constants out : Array aspis_core.field.QM31 16#usize)
    (hi : ∀ y ∈ initial.val, CanonQM31 y) (hc : ∀ y ∈ constants.val, CanonQM31 y)
    (p c : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 initial[i]!)
    (ec : ∀ i, i<16 → (c i).eval x=absQM31 constants[i]!)
    (success : aspis_statement.state_only_poseidon.full_round initial constants=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =(fullRoundPolynomial p c j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.full_round at success
  obtain ⟨middle,hloop,success⟩ := I1.bind_returns _ _ _ success
  unfold aspis_statement.poseidon2.POSEIDON2_WIDTH at hloop
  obtain ⟨cm,em⟩ := full_round_power_loop_readback platform initial constants middle hi hc hloop
  apply external_linear_lazy_polynomial platform mapRow middle out cm (fun i => (p i+c i)^5) x ?_ success
  intro i hi
  simp only [Polynomial.eval_pow,Polynomial.eval_add,ep i hi,ec i hi]
  exact (em ⟨i,hi⟩).symm

#print axioms fullRoundPolynomial_degree
#print axioms full_round_polynomial
end I3
