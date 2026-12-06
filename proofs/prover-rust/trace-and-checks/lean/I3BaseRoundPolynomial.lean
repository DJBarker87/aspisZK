import I3BasePowerLoop
import I3PoseidonFullRound
import I3PackedFullRound
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def baseConstantsPolynomial (constants : Array U32 16#usize) (i : Nat) : Polynomial QM31Exact :=
  C (baseToQ (absM31 constants[i]!))

theorem baseConstantsPolynomial_degree (constants : Array U32 16#usize) (i d : Nat) :
    (baseConstantsPolynomial constants i).natDegree≤d := by
  simp [baseConstantsPolynomial]

theorem base_round_polynomial (platform : I1.PlatformWord64) (mapRow : StdArrayMapExtensionLimbs19)
    (initial out : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize)
    (hi : ∀ y ∈ initial.val, CanonQM31 y) (hc : ∀ y ∈ constants.val, CanonM31 y)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 initial[i]!)
    (success : aspis_statement.state_only_poseidon.full_round_m31_constants initial constants=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =(fullRoundPolynomial p (baseConstantsPolynomial constants) j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.full_round_m31_constants at success
  obtain ⟨middle,hloop,success⟩ := I1.bind_returns _ _ _ success
  unfold aspis_statement.poseidon2.POSEIDON2_WIDTH at hloop
  obtain ⟨cm,em⟩ := base_full_power_loop_readback platform initial middle constants hi hc hloop
  apply external_linear_lazy_polynomial platform mapRow middle out cm
    (fun i => (p i+baseConstantsPolynomial constants i)^5) x ?_ success
  intro i hi
  simp only [Polynomial.eval_pow,Polynomial.eval_add,baseConstantsPolynomial,Polynomial.eval_C,ep i hi]
  exact (em ⟨i,hi⟩).symm

theorem packed_base_round_polynomial (platform : I1.PlatformWord64)
    (mapRow : StdArrayMapExtensionLimbs19) (mapAdd : StdArrayMapAddSum19)
    (initial : Array aspis_core.field.QM31 16#usize) (out : Array aspis_core.field.QM31 4#usize)
    (constants : Array U32 16#usize)
    (hi : ∀ y ∈ initial.val, CanonQM31 y) (hc : ∀ y ∈ constants.val, CanonM31 y)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 initial[i]!)
    (success : aspis_statement.state_only_poseidon.full_round_m31_constants_packed initial constants=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 4,
      absQM31 out[j.val]! =(fullRoundPackedPolynomial p (baseConstantsPolynomial constants) j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.full_round_m31_constants_packed at success
  obtain ⟨middle,hloop,success⟩ := I1.bind_returns _ _ _ success
  rw [packed_base_power_loop_attachment] at hloop
  unfold aspis_statement.poseidon2.POSEIDON2_WIDTH at hloop
  obtain ⟨cm,em⟩ := base_full_power_loop_readback platform initial middle constants hi hc hloop
  apply external_linear_packed_polynomial platform mapRow mapAdd middle out cm
    (fun i => (p i+baseConstantsPolynomial constants i)^5) x ?_ success
  intro i hi
  simp only [Polynomial.eval_pow,Polynomial.eval_add,baseConstantsPolynomial,Polynomial.eval_C,ep i hi]
  exact (em ⟨i,hi⟩).symm

#print axioms base_round_polynomial
#print axioms packed_base_round_polynomial
end I3
