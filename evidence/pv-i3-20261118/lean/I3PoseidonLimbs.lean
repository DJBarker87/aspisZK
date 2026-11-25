import I3PoseidonPower
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem extension_limbs_readback (q : aspis_core.field.QM31) (limbs : Array U32 4#usize)
    (success : aspis_statement.state_only_poseidon.extension_limbs q=ok limbs) :
    ∀ l : Fin 4, limbs[l.val]! =limbWord q l.val := by
  unfold aspis_statement.state_only_poseidon.extension_limbs at success
  cases Result.ok_injective success
  intro l
  fin_cases l <;> rfl

theorem extension_from_raw_limbs_readback (limbs : Array U64 4#usize) (out : aspis_core.field.QM31)
    (hb : ∀ l : Fin 4, limbs[l.val]!.val<2^62)
    (success : aspis_statement.state_only_poseidon.extension_from_raw_limbs limbs=ok out) :
    CanonQM31 out ∧ ∀ l : Fin 4, limbProjection l (absQM31 out)=(limbs[l.val]!.val : M31Exact) := by
  unfold aspis_statement.state_only_poseidon.extension_from_raw_limbs at success
  obtain ⟨v0,r0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v1,r1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c0,hc0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v2,r2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v3,r3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c1,hc1,success⟩ := I1.bind_returns _ _ _ success
  have e0 := I2.index_read limbs 0#usize v0 r0
  have e1 := I2.index_read limbs 1#usize v1 r1
  have e2 := I2.index_read limbs 2#usize v2 r2
  have e3 := I2.index_read limbs 3#usize v3 r3
  obtain ⟨cm0,em0⟩ := returned_total (m31_reduce_u62_refines v0 (by rw [e0]; exact hb 0)) h0
  obtain ⟨cm1,em1⟩ := returned_total (m31_reduce_u62_refines v1 (by rw [e1]; exact hb 1)) h1
  obtain ⟨cm2,em2⟩ := returned_total (m31_reduce_u62_refines v2 (by rw [e2]; exact hb 2)) h2
  obtain ⟨cm3,em3⟩ := returned_total (m31_reduce_u62_refines v3 (by rw [e3]; exact hb 3)) h3
  simp only [aspis_core.field.CM31.new] at hc0 hc1
  cases Result.ok_injective hc0
  cases Result.ok_injective hc1
  cases Result.ok_injective success
  refine ⟨⟨⟨cm0,cm1⟩,⟨cm2,cm3⟩⟩,?_⟩
  intro l
  fin_cases l
  · change absM31 m0=_
    rw [em0,e0]
    rfl
  · change absM31 m1=_
    rw [em1,e1]
    rfl
  · change absM31 m2=_
    rw [em2,e2]
    rfl
  · change absM31 m3=_
    rw [em3,e3]
    rfl

#print axioms extension_limbs_readback
#print axioms extension_from_raw_limbs_readback
end I3
