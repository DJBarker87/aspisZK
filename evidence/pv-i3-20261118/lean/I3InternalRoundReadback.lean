import I3InternalLinearPolynomial
import I3InternalRoundModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem internal_round_polynomial (platform : I1.PlatformWord64)
    (state out : Array aspis_core.field.QM31 16#usize) (constant : aspis_core.field.QM31)
    (ci : ∀ q ∈ state.val, CanonQM31 q) (cc : CanonQM31 constant)
    (p : Nat → Polynomial QM31Exact) (c : Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 state[i]!) (ec : c.eval x=absQM31 constant)
    (success : aspis_statement.state_only_poseidon.internal_round state constant=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =(internalRoundPolynomial p c j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.internal_round at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨added,ha,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨powered,hp,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨middle,hm,success⟩ := I1.bind_returns _ _ _ success
  have cq := I1.array_index_preserves CanonQM31 state ci 0#usize q hq
  obtain ⟨ca,ea⟩ := returned_total (qm31_add_refines q constant cq cc) ha
  obtain ⟨cp,epower⟩ := returned_total (poseidon_pow5_refines added ca) hp
  have cm := array_update_predicate CanonQM31 state middle 0#usize powered ci cp hm
  apply internal_linear_lazy_polynomial platform middle out cm (internalPowerPolynomial p c) x ?_ success
  intro i hi
  unfold internalPowerPolynomial
  by_cases hz : i=0
  · rw [ite_eq_left hz,Polynomial.eval_pow,Polynomial.eval_add,ep 0 (by decide),ec]
    have em0 : middle[0]! =powered := by
      simpa only [show (0#usize).val=0 from rfl] using
        I2.update_read_written state middle 0#usize powered (by simp [Array.length,Array.property]) hm
    have eq : q=state[0]! := by simpa using I2.index_read state 0#usize q hq
    rw [hz,em0,epower,ea,eq]
  · rw [ite_eq_right hz,ep i hi,I2.update_read_frame state middle 0#usize powered i (by simpa using Ne.symm hz) hm]

#print axioms internal_round_polynomial
end I3
