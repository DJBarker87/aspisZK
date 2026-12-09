import I3PoseidonGroupModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem external_group_step (platform : I1.PlatformWord64)
    (before after : Array aspis_core.field.QM31 16#usize) (group next : Usize)
    (hg : group.val<4) (hc : ∀ y ∈ before.val, CanonQM31 y)
    (success : aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body before group=ok (.cont (after,next))) :
    next.val=group.val+1 ∧ (∀ y ∈ after.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 after[j.val]! =matrixGroup (fun i => absQM31 before[i]!) group.val j.val := by
  unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body at success
  have hgt : group<4#usize := hg
  simp only [hgt,↓reduceIte,lift,bind_ok] at success
  obtain ⟨q0,r0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,r1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,r2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,r3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q4,rq4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨la0,hla0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q5,rq5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨la1,hla1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q6,rq6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨la2,hla2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q7,rq7,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨la3,hla3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b1,u0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b2,u1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b3,u2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b4,u3,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have eq4 : q4=q0 := by simpa [Array.getElem!_Nat_eq] using I2.index_read (Array.make 4#usize [q0,q1,q2,q3]) 0#usize q4 rq4
  have eq5 : q5=q1 := by simpa [Array.getElem!_Nat_eq] using I2.index_read (Array.make 4#usize [q0,q1,q2,q3]) 1#usize q5 rq5
  have eq6 : q6=q2 := by simpa [Array.getElem!_Nat_eq] using I2.index_read (Array.make 4#usize [q0,q1,q2,q3]) 2#usize q6 rq6
  have eq7 : q7=q3 := by simpa [Array.getElem!_Nat_eq] using I2.index_read (Array.make 4#usize [q0,q1,q2,q3]) 3#usize q7 rq7
  unfold aspis_statement.state_only_poseidon.extension_limbs at hla0 hla1 hla2 hla3
  have ela0 : la0=extensionLimbsModel q0 := by rw [← eq4]; exact (Result.ok_injective hla0).symm
  have ela1 : la1=extensionLimbsModel q1 := by rw [← eq5]; exact (Result.ok_injective hla1).symm
  have ela2 : la2=extensionLimbsModel q2 := by rw [← eq6]; exact (Result.ok_injective hla2).symm
  have ela3 : la3=extensionLimbsModel q3 := by rw [← eq7]; exact (Result.ok_injective hla3).symm
  let start := Usize.wrapping_mul 4#usize group
  have hs : start.val=4*group.val := by
    simpa only [start,show (4#usize).val=4 from rfl] using I2.wrap_mul_small platform 4#usize group (by simp; omega)
  have hadd : ∀ d : Usize, d.val≤3 → (Usize.wrapping_add start d).val=4*group.val+d.val := by
    intro d hd
    rw [I2.wrap_add_small platform start d (by rw [hs]; omega),hs]
  have q0e := I2.index_read before start q0 r0
  have q1e := I2.index_read before (Usize.wrapping_add start 1#usize) q1 r1
  have q2e := I2.index_read before (Usize.wrapping_add start 2#usize) q2 r2
  have q3e := I2.index_read before (Usize.wrapping_add start 3#usize) q3 r3
  rw [hs] at q0e
  rw [hadd 1#usize (by decide)] at q1e
  rw [hadd 2#usize (by decide)] at q2e
  rw [hadd 3#usize (by decide)] at q3e
  have hmap : extensionMapModel (Array.make 4#usize [q0,q1,q2,q3]) = ok (Array.make 4#usize [la0,la1,la2,la3]) := by
    rw [ela0,ela1,ela2,ela3]; rfl
  obtain ⟨c0,e0⟩ := mapped_matrix_row_readback platform (Array.make 4#usize [q0,q1,q2,q3]) _ 0#usize v0 (by decide) hmap h0
  obtain ⟨c1,e1⟩ := mapped_matrix_row_readback platform (Array.make 4#usize [q0,q1,q2,q3]) _ 1#usize v1 (by decide) hmap h1
  obtain ⟨c2,e2⟩ := mapped_matrix_row_readback platform (Array.make 4#usize [q0,q1,q2,q3]) _ 2#usize v2 (by decide) hmap h2
  obtain ⟨c3,e3⟩ := mapped_matrix_row_readback platform (Array.make 4#usize [q0,q1,q2,q3]) _ 3#usize v3 (by decide) hmap h3
  have cb1 := array_update_predicate CanonQM31 before b1 start v0 hc c0 u0
  have cb2 := array_update_predicate CanonQM31 b1 b2 (Usize.wrapping_add start 1#usize) v1 cb1 c1 u1
  have cb3 := array_update_predicate CanonQM31 b2 b3 (Usize.wrapping_add start 2#usize) v2 cb2 c2 u2
  have cb4 := array_update_predicate CanonQM31 b3 after (Usize.wrapping_add start 3#usize) v3 cb3 c3 u3
  refine ⟨?_,cb4,?_⟩
  · simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform group 1#usize (by simp; omega)
  · intro j
    rw [array_update_decode_i3 b3 after (Usize.wrapping_add start 3#usize) v3 (by rw [hadd 3#usize (by decide)]; simp; omega) u3 j.val,
      array_update_decode_i3 b2 b3 (Usize.wrapping_add start 2#usize) v2 (by rw [hadd 2#usize (by decide)]; simp; omega) u2 j.val,
      array_update_decode_i3 b1 b2 (Usize.wrapping_add start 1#usize) v1 (by rw [hadd 1#usize (by decide)]; simp; omega) u1 j.val,
      array_update_decode_i3 before b1 start v0 (by rw [hs]; simp; omega) u0 j.val]
    simp only [hadd 1#usize (by decide),hadd 2#usize (by decide),hadd 3#usize (by decide),hs,
      show (1#usize).val=1 from rfl,show (2#usize).val=2 from rfl,show (3#usize).val=3 from rfl]
    have e0' : absQM31 v0=externalMatrixRow 0 (absQM31 q0) (absQM31 q1) (absQM31 q2) (absQM31 q3) := by simpa [Array.getElem!_Nat_eq] using e0
    have e1' : absQM31 v1=externalMatrixRow 1 (absQM31 q0) (absQM31 q1) (absQM31 q2) (absQM31 q3) := by simpa [Array.getElem!_Nat_eq] using e1
    have e2' : absQM31 v2=externalMatrixRow 2 (absQM31 q0) (absQM31 q1) (absQM31 q2) (absQM31 q3) := by simpa [Array.getElem!_Nat_eq] using e2
    have e3' : absQM31 v3=externalMatrixRow 3 (absQM31 q0) (absQM31 q1) (absQM31 q2) (absQM31 q3) := by simpa [Array.getElem!_Nat_eq] using e3
    rw [e0',e1',e2',e3',q0e,q1e,q2e,q3e]
    simp only [show (1#usize).val=1 from rfl,show (2#usize).val=2 from rfl,show (3#usize).val=3 from rfl]
    unfold matrixGroup
    by_cases hj : j.val/4=group.val
    · rw [ite_eq_left hj]
      have cases4 : j.val=4*group.val ∨ j.val=4*group.val+1 ∨ j.val=4*group.val+2 ∨ j.val=4*group.val+3 := by omega
      rcases cases4 with h | h | h | h <;> simp [h]
    · have h0n : j.val≠4*group.val := by omega
      have h1n : j.val≠4*group.val+1 := by omega
      have h2n : j.val≠4*group.val+2 := by omega
      have h3n : j.val≠4*group.val+3 := by omega
      simp only [hj,h0n,h1n,h2n,h3n,↓reduceIte]

#print axioms external_group_step
end I3
