import I3PackedGroupLoop
import I3MapAddSumReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

theorem external_linear_packed_polynomial (platform : I1.PlatformWord64)
    (input : Array aspis_core.field.QM31 16#usize) (out : Array aspis_core.field.QM31 4#usize)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 input[i]!)
    (success : aspis_statement.state_only_poseidon.external_linear_packed input=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 4, absQM31 out[j.val]! =(packedExternalPolynomial p j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.external_linear_packed at success
  obtain ⟨localPacked,hlocal,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨s0,hs0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨s1,hs1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨s2,hs2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨sum,hsum,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨o0,ho0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨o1,ho1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨o2,ho2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨o3,ho3,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  obtain ⟨cl,el⟩ := packed_group_loop platform input localPacked ci p x ep hlocal
  have c0 := I1.array_index_preserves CanonQM31 localPacked cl 0#usize q0 h0
  have c1 := I1.array_index_preserves CanonQM31 localPacked cl 1#usize q1 h1
  have c2 := I1.array_index_preserves CanonQM31 localPacked cl 2#usize q2 h2
  have c3 := I1.array_index_preserves CanonQM31 localPacked cl 3#usize q3 h3
  obtain ⟨cs0,es0⟩ := returned_total (qm31_add_refines aspis_core.field.QM31.ZERO q0 qm31_zero_canon c0) hs0
  obtain ⟨cs1,es1⟩ := returned_total (qm31_add_refines s0 q1 cs0 c1) hs1
  obtain ⟨cs2,es2⟩ := returned_total (qm31_add_refines s1 q2 cs1 c2) hs2
  obtain ⟨cs,es⟩ := returned_total (qm31_add_refines s2 q3 cs2 c3) hsum
  have r0 : q0=localPacked[0]! := by simpa using I2.index_read localPacked 0#usize q0 h0
  have r1 : q1=localPacked[1]! := by simpa using I2.index_read localPacked 1#usize q1 h1
  have r2 : q2=localPacked[2]! := by simpa using I2.index_read localPacked 2#usize q2 h2
  have r3 : q3=localPacked[3]! := by simpa using I2.index_read localPacked 3#usize q3 h3
  have eg0 : absQM31 localPacked[0]! =(packedGroupPolynomial p 0).eval x := el 0
  have eg1 : absQM31 localPacked[1]! =(packedGroupPolynomial p 1).eval x := el 1
  have eg2 : absQM31 localPacked[2]! =(packedGroupPolynomial p 2).eval x := el 2
  have eg3 : absQM31 localPacked[3]! =(packedGroupPolynomial p 3).eval x := el 3
  have esum : (∑ g : Fin 4, packedGroupPolynomial p g.val).eval x=absQM31 sum := by
    rw [es,es2,es1,es0,absQM31_zero,zero_add,r0,r1,r2,r3,eg0,eg1,eg2,eg3]
    simp [Polynomial.eval_finsetSum,Fin.sum_univ_succ]
    ring
  have hm : ∀ j : Fin 4, aspis_core.field.QM31.add localPacked[j.val]! sum = ok (Array.make 4#usize [o0, o1, o2, o3])[j.val]! := by
    intro j
    fin_cases j
    · simpa [Array.getElem!_Nat_eq, r0] using ho0
    · simpa [Array.getElem!_Nat_eq, r1] using ho1
    · simpa [Array.getElem!_Nat_eq, r2] using ho2
    · simpa [Array.getElem!_Nat_eq, r3] using ho3
  obtain ⟨cout,eout⟩ := mapped_add_sum_polynomial localPacked (Array.make 4#usize [o0, o1, o2, o3]) sum cl cs
    (fun i => packedGroupPolynomial p i) (∑ g : Fin 4, packedGroupPolynomial p g.val) x
    (fun i hi => (el ⟨i,hi⟩).symm) esum hm
  exact ⟨cout,fun j => eout j⟩

#print axioms external_linear_packed_polynomial
end I3
