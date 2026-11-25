import CompilerRowLiftColumns23
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The 26 lifted lanes of `semantic_columns` are the lifted c1 columns. -/
theorem semantic_columns_lane23 (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hl : ∀ i, i<26 → (c1[i]!).val.length ≤ 1024)
    (h : host_semantic.semantic_columns c1 h1 g d=ok columns) :
    ∀ i, i<26 → (columns[i]!).val=(c1[i]!).val.map nativeLiftM31 := by
  unfold host_semantic.semantic_columns at h
  obtain ⟨a0,ha0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b0,hb0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1,ha1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b1,hb1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a2,ha2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2,hb2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a3,ha3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3,hb3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a4,ha4,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4,hb4,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a5,ha5,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b5,hb5,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a6,ha6,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b6,hb6,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a7,ha7,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b7,hb7,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a8,ha8,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b8,hb8,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a9,ha9,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b9,hb9,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a10,ha10,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b10,hb10,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a11,ha11,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b11,hb11,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a12,ha12,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b12,hb12,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a13,ha13,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b13,hb13,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a14,ha14,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b14,hb14,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a15,ha15,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b15,hb15,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a16,ha16,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b16,hb16,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a17,ha17,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b17,hb17,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a18,ha18,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b18,hb18,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a19,ha19,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b19,hb19,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a20,ha20,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b20,hb20,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a21,ha21,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b21,hb21,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a22,ha22,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b22,hb22,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a23,ha23,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b23,hb23,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a24,ha24,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b24,hb24,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a25,ha25,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b25,hb25,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨s0,hs0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v52,hv52,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨s1,hs1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v53,hv53,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨s2,hs2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v54,hv54,h⟩ := I1.bind_returns _ _ _ h
  have hc := Result.ok_injective h
  have R : ∀ k : Nat, ∀ (a : Usize) (w : alloc.vec.Vec aspis_core.field.M31), a.val=k →
      Array.index_usize c1 a=ok w → w=c1[k]! := by
    intro k a w hk hw
    rw [I2.index_read _ _ _ hw,hk]
  intro i hi
  rw [← hc]
  interval_cases i
  · have e := R 0 0#usize a0 rfl ha0
    have r := lift_column_read23 a0 (by rw [e]; exact hl 0 (by omega)) b0 hb0
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 1 1#usize a1 rfl ha1
    have r := lift_column_read23 a1 (by rw [e]; exact hl 1 (by omega)) b1 hb1
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 2 2#usize a2 rfl ha2
    have r := lift_column_read23 a2 (by rw [e]; exact hl 2 (by omega)) b2 hb2
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 3 3#usize a3 rfl ha3
    have r := lift_column_read23 a3 (by rw [e]; exact hl 3 (by omega)) b3 hb3
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 4 4#usize a4 rfl ha4
    have r := lift_column_read23 a4 (by rw [e]; exact hl 4 (by omega)) b4 hb4
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 5 5#usize a5 rfl ha5
    have r := lift_column_read23 a5 (by rw [e]; exact hl 5 (by omega)) b5 hb5
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 6 6#usize a6 rfl ha6
    have r := lift_column_read23 a6 (by rw [e]; exact hl 6 (by omega)) b6 hb6
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 7 7#usize a7 rfl ha7
    have r := lift_column_read23 a7 (by rw [e]; exact hl 7 (by omega)) b7 hb7
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 8 8#usize a8 rfl ha8
    have r := lift_column_read23 a8 (by rw [e]; exact hl 8 (by omega)) b8 hb8
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 9 9#usize a9 rfl ha9
    have r := lift_column_read23 a9 (by rw [e]; exact hl 9 (by omega)) b9 hb9
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 10 10#usize a10 rfl ha10
    have r := lift_column_read23 a10 (by rw [e]; exact hl 10 (by omega)) b10 hb10
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 11 11#usize a11 rfl ha11
    have r := lift_column_read23 a11 (by rw [e]; exact hl 11 (by omega)) b11 hb11
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 12 12#usize a12 rfl ha12
    have r := lift_column_read23 a12 (by rw [e]; exact hl 12 (by omega)) b12 hb12
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 13 13#usize a13 rfl ha13
    have r := lift_column_read23 a13 (by rw [e]; exact hl 13 (by omega)) b13 hb13
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 14 14#usize a14 rfl ha14
    have r := lift_column_read23 a14 (by rw [e]; exact hl 14 (by omega)) b14 hb14
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 15 15#usize a15 rfl ha15
    have r := lift_column_read23 a15 (by rw [e]; exact hl 15 (by omega)) b15 hb15
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 16 16#usize a16 rfl ha16
    have r := lift_column_read23 a16 (by rw [e]; exact hl 16 (by omega)) b16 hb16
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 17 17#usize a17 rfl ha17
    have r := lift_column_read23 a17 (by rw [e]; exact hl 17 (by omega)) b17 hb17
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 18 18#usize a18 rfl ha18
    have r := lift_column_read23 a18 (by rw [e]; exact hl 18 (by omega)) b18 hb18
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 19 19#usize a19 rfl ha19
    have r := lift_column_read23 a19 (by rw [e]; exact hl 19 (by omega)) b19 hb19
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 20 20#usize a20 rfl ha20
    have r := lift_column_read23 a20 (by rw [e]; exact hl 20 (by omega)) b20 hb20
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 21 21#usize a21 rfl ha21
    have r := lift_column_read23 a21 (by rw [e]; exact hl 21 (by omega)) b21 hb21
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 22 22#usize a22 rfl ha22
    have r := lift_column_read23 a22 (by rw [e]; exact hl 22 (by omega)) b22 hb22
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 23 23#usize a23 rfl ha23
    have r := lift_column_read23 a23 (by rw [e]; exact hl 23 (by omega)) b23 hb23
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 24 24#usize a24 rfl ha24
    have r := lift_column_read23 a24 (by rw [e]; exact hl 24 (by omega)) b24 hb24
    rw [e] at r
    simpa [Array.make] using r
  · have e := R 25 25#usize a25 rfl ha25
    have r := lift_column_read23 a25 (by rw [e]; exact hl 25 (by omega)) b25 hb25
    rw [e] at r
    simpa [Array.make] using r

#print axioms semantic_columns_lane23
end I3
