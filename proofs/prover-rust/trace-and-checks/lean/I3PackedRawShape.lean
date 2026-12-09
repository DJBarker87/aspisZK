import I3PackedBoundConstant
import I3PackedWord1
import I3PackedWord2
import I3PackedWord3
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem packed_raw_shape (input : Array aspis_core.field.QM31 4#usize) (out : Array U64 4#usize)
    (success : aspis_statement.state_only_poseidon.external_local_packed_raw input=ok out) :
    ∃ limbs : Array (Array U32 4#usize) 4#usize, ∃ table : Array (Array U64 4#usize) 4#usize,
      (∀ i : Fin 4,
        (limbs[i.val]!)[0]! = input[i.val]!.c0.a ∧
        (limbs[i.val]!)[1]! = input[i.val]!.c0.b ∧
        (limbs[i.val]!)[2]! = input[i.val]!.c1.a ∧
        (limbs[i.val]!)[3]! = input[i.val]!.c1.b) ∧
      core.array.from_fn 4#usize aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644 limbs=ok table ∧
      out=Array.make 4#usize [
        packedRawWord0 (fun r l => (table[r]!)[l]!) 15032385529#u64,
        packedRawWord1 (fun r l => (table[r]!)[l]!) 15032385529#u64,
        packedRawWord2 (fun r l => (table[r]!)[l]!) 15032385529#u64,
        packedRawWord3 (fun r l => (table[r]!)[l]!) 15032385529#u64] := by
  unfold aspis_statement.state_only_poseidon.external_local_packed_raw at success
  obtain ⟨q0,hq0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨la0,hla0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨la1,hla1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨la2,hla2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,hq3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨la3,hla3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨table,htable,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨check,hcheck,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨B,hB,success⟩ := I1.bind_returns _ _ _ success
  simp only [lift,bind_ok] at success
  have eB : B=15032385529#u64 := Result.ok_injective (hB.symm.trans packed_modulus_bound_run)
  have eq0 : q0=input[0]! := by simpa only [show (0#usize).val=0 from rfl] using I2.index_read input 0#usize q0 hq0
  have eq1 : q1=input[1]! := by simpa only [show (1#usize).val=1 from rfl] using I2.index_read input 1#usize q1 hq1
  have eq2 : q2=input[2]! := by simpa only [show (2#usize).val=2 from rfl] using I2.index_read input 2#usize q2 hq2
  have eq3 : q3=input[3]! := by simpa only [show (3#usize).val=3 from rfl] using I2.index_read input 3#usize q3 hq3
  unfold aspis_statement.state_only_poseidon.extension_limbs at hla0 hla1 hla2 hla3
  have ela0 : la0=Array.make 4#usize [q0.c0.a,q0.c0.b,q0.c1.a,q0.c1.b] := (Result.ok_injective hla0).symm
  have ela1 : la1=Array.make 4#usize [q1.c0.a,q1.c0.b,q1.c1.a,q1.c1.b] := (Result.ok_injective hla1).symm
  have ela2 : la2=Array.make 4#usize [q2.c0.a,q2.c0.b,q2.c1.a,q2.c1.b] := (Result.ok_injective hla2).symm
  have ela3 : la3=Array.make 4#usize [q3.c0.a,q3.c0.b,q3.c1.a,q3.c1.b] := (Result.ok_injective hla3).symm
  have hlimbs : ∀ i : Fin 4,
      ((Array.make 4#usize [la0, la1, la2, la3])[i.val]!)[0]! = input[i.val]!.c0.a ∧
      ((Array.make 4#usize [la0, la1, la2, la3])[i.val]!)[1]! = input[i.val]!.c0.b ∧
      ((Array.make 4#usize [la0, la1, la2, la3])[i.val]!)[2]! = input[i.val]!.c1.a ∧
      ((Array.make 4#usize [la0, la1, la2, la3])[i.val]!)[3]! = input[i.val]!.c1.b := by
    intro i
    fin_cases i
    · rw [← eq0]; simp [ela0, Array.getElem!_Nat_eq]
    · rw [← eq1]; simp [ela1, Array.getElem!_Nat_eq]
    · rw [← eq2]; simp [ela2, Array.getElem!_Nat_eq]
    · rw [← eq3]; simp [ela3, Array.getElem!_Nat_eq]
  obtain ⟨v_a,h_a,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i,h_i,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_a1,h_a1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i3,h_i3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_a2,h_a2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i5,h_i5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i8,h_i8,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_a3,h_a3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i10,h_i10,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i12,h_i12,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i15,h_i15,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i16,h_i16,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i18,h_i18,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i20,h_i20,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i23,h_i23,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i27,h_i27,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i29,h_i29,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i32,h_i32,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i34,h_i34,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i36,h_i36,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i38,h_i38,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i39,h_i39,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i41,h_i41,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v_i43,h_i43,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  refine ⟨Array.make 4#usize [la0, la1, la2, la3],table,hlimbs,htable,?_⟩
  have e_a : v_a=table[0]! := by simpa only [show (0#usize).val=0 from rfl] using I2.index_read table 0#usize v_a h_a
  have e_i : v_i=v_a[0]! := by simpa only [show (0#usize).val=0 from rfl] using I2.index_read v_a 0#usize v_i h_i
  have e_a1 : v_a1=table[1]! := by simpa only [show (1#usize).val=1 from rfl] using I2.index_read table 1#usize v_a1 h_a1
  have e_i3 : v_i3=v_a1[1]! := by simpa only [show (1#usize).val=1 from rfl] using I2.index_read v_a1 1#usize v_i3 h_i3
  have e_a2 : v_a2=table[2]! := by simpa only [show (2#usize).val=2 from rfl] using I2.index_read table 2#usize v_a2 h_a2
  have e_i5 : v_i5=v_a2[2]! := by simpa only [show (2#usize).val=2 from rfl] using I2.index_read v_a2 2#usize v_i5 h_i5
  have e_i8 : v_i8=v_a2[3]! := by simpa only [show (3#usize).val=3 from rfl] using I2.index_read v_a2 3#usize v_i8 h_i8
  have e_a3 : v_a3=table[3]! := by simpa only [show (3#usize).val=3 from rfl] using I2.index_read table 3#usize v_a3 h_a3
  have e_i10 : v_i10=v_a3[2]! := by simpa only [show (2#usize).val=2 from rfl] using I2.index_read v_a3 2#usize v_i10 h_i10
  have e_i12 : v_i12=v_a3[3]! := by simpa only [show (3#usize).val=3 from rfl] using I2.index_read v_a3 3#usize v_i12 h_i12
  have e_i15 : v_i15=v_a[1]! := by simpa only [show (1#usize).val=1 from rfl] using I2.index_read v_a 1#usize v_i15 h_i15
  have e_i16 : v_i16=v_a1[0]! := by simpa only [show (0#usize).val=0 from rfl] using I2.index_read v_a1 0#usize v_i16 h_i16
  have e_i18 : v_i18=v_a2[2]! := by simpa only [show (2#usize).val=2 from rfl] using I2.index_read v_a2 2#usize v_i18 h_i18
  have e_i20 : v_i20=v_a2[3]! := by simpa only [show (3#usize).val=3 from rfl] using I2.index_read v_a2 3#usize v_i20 h_i20
  have e_i23 : v_i23=v_a3[2]! := by simpa only [show (2#usize).val=2 from rfl] using I2.index_read v_a3 2#usize v_i23 h_i23
  have e_i27 : v_i27=v_a3[3]! := by simpa only [show (3#usize).val=3 from rfl] using I2.index_read v_a3 3#usize v_i27 h_i27
  have e_i29 : v_i29=v_a[2]! := by simpa only [show (2#usize).val=2 from rfl] using I2.index_read v_a 2#usize v_i29 h_i29
  have e_i32 : v_i32=v_a1[3]! := by simpa only [show (3#usize).val=3 from rfl] using I2.index_read v_a1 3#usize v_i32 h_i32
  have e_i34 : v_i34=v_a2[0]! := by simpa only [show (0#usize).val=0 from rfl] using I2.index_read v_a2 0#usize v_i34 h_i34
  have e_i36 : v_i36=v_a3[1]! := by simpa only [show (1#usize).val=1 from rfl] using I2.index_read v_a3 1#usize v_i36 h_i36
  have e_i38 : v_i38=v_a[3]! := by simpa only [show (3#usize).val=3 from rfl] using I2.index_read v_a 3#usize v_i38 h_i38
  have e_i39 : v_i39=v_a1[2]! := by simpa only [show (2#usize).val=2 from rfl] using I2.index_read v_a1 2#usize v_i39 h_i39
  have e_i41 : v_i41=v_a2[1]! := by simpa only [show (1#usize).val=1 from rfl] using I2.index_read v_a2 1#usize v_i41 h_i41
  have e_i43 : v_i43=v_a3[0]! := by simpa only [show (0#usize).val=0 from rfl] using I2.index_read v_a3 0#usize v_i43 h_i43
  rw [eB,e_i43,e_i41,e_i39,e_i38,e_i36,e_i34,e_i32,e_i29,e_i27,e_i23,e_i20,e_i18,e_i16,e_i15,e_i12,e_i10,e_a3,e_i8,e_i5,e_a2,e_i3,e_a1,e_i,e_a]
  rfl

#print axioms packed_raw_shape
end I3
