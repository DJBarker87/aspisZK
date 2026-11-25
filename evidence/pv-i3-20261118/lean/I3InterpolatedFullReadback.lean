import I3InterpolatedColumnsReadback
import I3PackedFullRound
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem interpolated_full_pair_packed_polynomial (platform : I1.PlatformWord64)
    (mapLimbs : StdArrayMapExtensionLimbs19) (mapAdd : StdArrayMapAddSum19)
    (input localSelectors : Array aspis_core.field.QM31 16#usize) (out : Array aspis_core.field.QM31 4#usize)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (cl : ∀ q ∈ localSelectors.val, CanonQM31 q)
    (p low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 input[i]!)
    (el : ∀ i, i<16 → (low i).eval x=absQM31 localSelectors[i]!)
    (success : aspis_statement.state_only_poseidon.interpolated_full_pair_packed input localSelectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 4,
      absQM31 out[j.val]! =(interpolatedFullPackedPolynomial p low j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.interpolated_full_pair_packed at success
  obtain ⟨q0,hq0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a0,ha0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a1,ha1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a2,ha2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨even,heven,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a3,ha3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a4,ha4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a5,ha5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨odd,hodd,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨middle,hmiddle,success⟩ := I1.bind_returns _ _ _ success
  have eq0 : q0=localSelectors[1]! := by simpa using I2.index_read localSelectors 1#usize q0 hq0
  have eq1 : q1=localSelectors[9]! := by simpa using I2.index_read localSelectors 9#usize q1 hq1
  have eq2 : q2=localSelectors[10]! := by simpa using I2.index_read localSelectors 10#usize q2 hq2
  rw [eq0,eq1,eq2] at heven hodd
  have ca0 := I1.array_index_preserves (fun row : Array U32 16#usize => ∀ q ∈ row.val, CanonM31 q)
    aspis_statement.poseidon2.EXTERNAL_INITIAL external_initial_canonical 2#usize a0 ha0
  have ca1 := I1.array_index_preserves (fun row : Array U32 16#usize => ∀ q ∈ row.val, CanonM31 q)
    aspis_statement.poseidon2.EXTERNAL_FINAL external_final_canonical 0#usize a1 ha1
  have ca2 := I1.array_index_preserves (fun row : Array U32 16#usize => ∀ q ∈ row.val, CanonM31 q)
    aspis_statement.poseidon2.EXTERNAL_FINAL external_final_canonical 2#usize a2 ha2
  have ca3 := I1.array_index_preserves (fun row : Array U32 16#usize => ∀ q ∈ row.val, CanonM31 q)
    aspis_statement.poseidon2.EXTERNAL_INITIAL external_initial_canonical 3#usize a3 ha3
  have ca4 := I1.array_index_preserves (fun row : Array U32 16#usize => ∀ q ∈ row.val, CanonM31 q)
    aspis_statement.poseidon2.EXTERNAL_FINAL external_final_canonical 1#usize a4 ha4
  have ca5 := I1.array_index_preserves (fun row : Array U32 16#usize => ∀ q ∈ row.val, CanonM31 q)
    aspis_statement.poseidon2.EXTERNAL_FINAL external_final_canonical 3#usize a5 ha5
  obtain ⟨ce,ee⟩ := interpolated_columns_from_low platform localSelectors even a0 a1 a2 cl ca0 ca1 ca2 low x el heven
  obtain ⟨co,eo⟩ := interpolated_columns_from_low platform localSelectors odd a3 a4 a5 cl ca3 ca4 ca5 low x el hodd
  have ea0 : a0=aspis_statement.poseidon2.EXTERNAL_INITIAL[2]! := by simpa using I2.index_read _ 2#usize a0 ha0
  have ea1 : a1=aspis_statement.poseidon2.EXTERNAL_FINAL[0]! := by simpa using I2.index_read _ 0#usize a1 ha1
  have ea2 : a2=aspis_statement.poseidon2.EXTERNAL_FINAL[2]! := by simpa using I2.index_read _ 2#usize a2 ha2
  have ea3 : a3=aspis_statement.poseidon2.EXTERNAL_INITIAL[3]! := by simpa using I2.index_read _ 3#usize a3 ha3
  have ea4 : a4=aspis_statement.poseidon2.EXTERNAL_FINAL[1]! := by simpa using I2.index_read _ 1#usize a4 ha4
  have ea5 : a5=aspis_statement.poseidon2.EXTERNAL_FINAL[3]! := by simpa using I2.index_read _ 3#usize a5 ha5
  rw [ea0,ea1,ea2] at ee
  rw [ea3,ea4,ea5] at eo
  obtain ⟨cm,em⟩ := full_round_polynomial platform mapLimbs input even middle ci ce p (evenFullConstantPolynomial low) x ep
    (fun i hi => (ee i hi).symm) hmiddle
  exact full_round_packed_polynomial platform mapLimbs mapAdd middle odd out cm co
    (fullRoundPolynomial p (evenFullConstantPolynomial low)) (oddFullConstantPolynomial low) x
    (fun i hi => (em ⟨i,hi⟩).symm) (fun i hi => (eo i hi).symm) success

#print axioms interpolated_full_pair_packed_polynomial
end I3
