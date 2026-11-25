import I3PackedExternalModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem packed_group_step (platform : I1.PlatformWord64) (mapRow : StdArrayMapExtensionLimbs19)
    (input : Array aspis_core.field.QM31 16#usize) (before after : Array aspis_core.field.QM31 4#usize)
    (group next : Usize) (hg : group.val<4)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 input[i]!)
    (success : aspis_statement.state_only_poseidon.external_linear_packed_loop.body input before group=ok (.cont (after,next))) :
    next.val=group.val+1 ∧ (∀ q ∈ after.val, CanonQM31 q) ∧ ∀ j : Fin 4,
      absQM31 after[j.val]! =if j.val=group.val then (packedGroupPolynomial p group.val).eval x else absQM31 before[j.val]! := by
  unfold aspis_statement.state_only_poseidon.external_linear_packed_loop.body at success
  have cond : group<4#usize := hg
  simp only [cond,↓reduceIte,lift,bind_ok] at success
  obtain ⟨q0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨packed,hpacked,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨updated,hupdated,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  let start := Usize.wrapping_mul 4#usize group
  have hs : start.val=4*group.val := by
    simpa only [start,show (4#usize).val=4 from rfl] using I2.wrap_mul_small platform 4#usize group (by simp; omega)
  have hadd : ∀ d : Usize, d.val≤3 → (Usize.wrapping_add start d).val=4*group.val+d.val := by
    intro d hd
    rw [I2.wrap_add_small platform start d (by rw [hs]; omega),hs]
  have e0 := I2.index_read input start q0 h0
  have e1 := I2.index_read input (Usize.wrapping_add start 1#usize) q1 h1
  have e2 := I2.index_read input (Usize.wrapping_add start 2#usize) q2 h2
  have e3 := I2.index_read input (Usize.wrapping_add start 3#usize) q3 h3
  rw [hs] at e0
  rw [hadd 1#usize (by decide)] at e1
  rw [hadd 2#usize (by decide)] at e2
  rw [hadd 3#usize (by decide)] at e3
  have c0 := I1.array_index_preserves CanonQM31 input ci _ q0 h0
  have c1 := I1.array_index_preserves CanonQM31 input ci _ q1 h1
  have c2 := I1.array_index_preserves CanonQM31 input ci _ q2 h2
  have c3 := I1.array_index_preserves CanonQM31 input ci _ q3 h3
  have cq : ∀ q ∈ (Array.make 4#usize [q0,q1,q2,q3]).val, CanonQM31 q := by simp [Array.make_val,c0,c1,c2,c3]
  obtain ⟨cpacked,epacked⟩ := external_local_packed_polynomial mapRow (Array.make 4#usize [q0,q1,q2,q3]) packed cq
    (fun i => p (4*group.val+i)) x (by
      intro i hi
      have cases4 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases cases4 with rfl | rfl | rfl | rfl
      · simpa [Array.getElem!_Nat_eq,e0] using ep (4*group.val) (by omega)
      · simpa [Array.getElem!_Nat_eq,e1] using ep (4*group.val+1) (by omega)
      · simpa [Array.getElem!_Nat_eq,e2] using ep (4*group.val+2) (by omega)
      · simpa [Array.getElem!_Nat_eq,e3] using ep (4*group.val+3) (by omega)) hpacked
  refine ⟨?_,array_update_predicate CanonQM31 before after group packed cb cpacked hupdated,?_⟩
  · simpa using I2.wrap_add_small platform group 1#usize (by simp; omega)
  · intro j
    rw [array_update_decode_i3 before after group packed hg hupdated j.val,epacked]
    rfl

#print axioms packed_group_step
end I3
