import I3PackedFullRoundModel
import I3PackedFullPower
import I3PackedExternalReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem full_round_packed_polynomial (platform : I1.PlatformWord64)
    (mapLimbs : StdArrayMapExtensionLimbs19) (mapAdd : StdArrayMapAddSum19)
    (initial constants : Array aspis_core.field.QM31 16#usize) (out : Array aspis_core.field.QM31 4#usize)
    (hi : ∀ y ∈ initial.val, CanonQM31 y) (hc : ∀ y ∈ constants.val, CanonQM31 y)
    (p c : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 initial[i]!)
    (ec : ∀ i, i<16 → (c i).eval x=absQM31 constants[i]!)
    (success : aspis_statement.state_only_poseidon.full_round_packed initial constants=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 4,
      absQM31 out[j.val]! =(fullRoundPackedPolynomial p c j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.full_round_packed at success
  obtain ⟨middle,hloop,success⟩ := I1.bind_returns _ _ _ success
  rw [packed_full_power_loop_attachment] at hloop
  unfold aspis_statement.poseidon2.POSEIDON2_WIDTH at hloop
  obtain ⟨cm,em⟩ := full_round_power_loop_readback platform initial constants middle hi hc hloop
  apply external_linear_packed_polynomial platform mapLimbs mapAdd middle out cm (fun i => (p i+c i)^5) x ?_ success
  intro i hi
  simp only [Polynomial.eval_pow,Polynomial.eval_add,ep i hi,ec i hi]
  exact (em ⟨i,hi⟩).symm

#print axioms full_round_packed_polynomial
end I3
