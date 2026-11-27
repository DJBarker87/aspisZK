import ColumnShape36d
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

theorem setslice_cat36 {α : Type} (o A B : List α) (ho : o.length = 8) (hA : A.length = 4) (hB : B.length = 4) :
    (o.setSlice! 0 A).setSlice! 4 B = A ++ B ∧ (List.slice 4 8 (o.setSlice! 0 A)).length = 4 := by
  have e : o.setSlice! 0 A = A ++ o.drop 4 := by
    have hm : min 4 o.length = 4 := by omega
    simp [List.setSlice!, hA, hm]
  have e2 : (o.drop 4).length = 4 := by simp [ho]
  refine ⟨?_, ?_⟩
  · rw [e]
    simp [List.setSlice!, hA, hB, e2, List.take_append, List.drop_append]
  · rw [e]
    simp [List.slice, List.drop_append, hA, e2]

theorem cm31_write36 (c : aspis_core.field.CM31) (out s' : Slice U8) (hl : out.val.length = 8)
    (h : aspis_core.field.CM31.write_le_bytes c out = ok s') :
    s'.val = (core.num.U32.to_le_bytes c.a).val ++ (core.num.U32.to_le_bytes c.b).val := by
  unfold aspis_core.field.CM31.write_le_bytes at h
  simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    aspis_core.field.M31.to_le_bytes, core.slice.Slice.copy_from_slice, lift, bind_ok] at h
  have hl' : out.length = 8 := hl
  have hA : (core.num.U32.to_le_bytes c.a).val.length = 4 := by simp
  have hB : (core.num.U32.to_le_bytes c.b).val.length = 4 := by simp
  simp [Slice.length, Slice.len, hl, UScalar.le_equiv, Array.to_slice] at h
  obtain ⟨hc1, hc2⟩ := setslice_cat36 out.val _ _ hl hA hB
  split at h
  · simp only [bind_ok] at h
    have e := Result.ok_injective h
    rw [← e]
    simpa only [Slice.from_val] using hc1
  · simp at h

theorem setslice_gen36 {α : Type} (o A B : List α) (ho : o.length = A.length + B.length) :
    (o.setSlice! 0 A).setSlice! A.length B = A ++ B ∧
    (List.slice A.length (A.length + B.length) (o.setSlice! 0 A)).length = B.length := by
  have e : o.setSlice! 0 A = A ++ o.drop A.length := by
    have hm : min A.length o.length = A.length := by omega
    simp [List.setSlice!, hm]
  have e2 : (o.drop A.length).length = B.length := by simp [ho]
  refine ⟨?_, ?_⟩
  · rw [e]
    simp [List.setSlice!, e2, List.take_append, List.drop_append]
  · rw [e]
    simp [List.slice, List.drop_append, e2]

theorem qm31_write36 (q : aspis_core.field.QM31) (out s' : Slice U8) (hl : out.val.length = 16)
    (h : aspis_core.field.QM31.write_le_bytes q out = ok s') :
    s'.val = ((core.num.U32.to_le_bytes q.c0.a).val ++ (core.num.U32.to_le_bytes q.c0.b).val) ++
      ((core.num.U32.to_le_bytes q.c1.a).val ++ (core.num.U32.to_le_bytes q.c1.b).val) := by
  unfold aspis_core.field.QM31.write_le_bytes at h
  simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at h
  have hl' : out.length = 16 := hl
  have c1 : (0#usize ≤ 8#usize ∧ ↑8#usize ≤ out.length) := by simp [UScalar.le_equiv, hl']
  rw [if_pos c1] at h
  simp only [bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := I1.bind_returns _ _ _ h
  have hsl : (Slice.from (List.slice (↑(0#usize : Usize)) (↑(8#usize : Usize)) out.val) (by simp)).val.length = 8 := by
    simp [Slice.from_val, List.slice, hl]
  have e1 := cm31_write36 _ _ _ hsl hs1
  have l1 : s1.val.length = 8 := by rw [e1]; simp
  have c2 : (8#usize ≤ 16#usize ∧ ↑16#usize ≤ (Slice.from ((out.val).setSlice! (↑(0#usize : Usize)) s1.val) (by simp)).length) := by
    simp [UScalar.le_equiv, Slice.length, Slice.from_val, hl, l1, List.length_setSlice!]
  beta_reduce at h
  rw [if_pos c2] at h
  simp only [bind_ok] at h
  obtain ⟨s3, hs3, h⟩ := I1.bind_returns _ _ _ h
  have e3 := cm31_write36 _ _ _ (by simp [Slice.from_val, List.slice, List.length_setSlice!, hl, l1]) hs3
  have l3 : s3.val.length = 8 := by rw [e3]; simp
  have hg := (setslice_gen36 out.val s1.val s3.val (by rw [hl, l1, l3])).1
  rw [l1] at hg
  have e := Result.ok_injective h
  rw [← e]
  simp only [Slice.from_val]
  simpa [e1, e3] using hg

theorem m31_from36 (v : U32) :
    aspis_core.field.M31.from_le_bytes (core.num.U32.to_le_bytes v) =
      ok (if v ≥ aspis_core.field.P then none else some v) := by
  unfold aspis_core.field.M31.from_le_bytes
  simp only [lift, bind_ok, u32_roundtrip36]
  split <;> rfl

theorem cm31_from36 (a b : U32) (s : Slice U8)
    (hs : s.val = (core.num.U32.to_le_bytes a).val ++ (core.num.U32.to_le_bytes b).val) :
    aspis_core.field.CM31.from_le_bytes s =
      ok (if a ≥ aspis_core.field.P ∨ b ≥ aspis_core.field.P then none else some ⟨a, b⟩) := by
  unfold aspis_core.field.CM31.from_le_bytes
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hA : (core.num.U32.to_le_bytes a).val.length = 4 := by simp
  have hB : (core.num.U32.to_le_bytes b).val.length = 4 := by simp
  have hlen : s.val.length = 8 := by rw [hs]; simp
  have hl8 : s.length = 8 := hlen
  obtain ⟨-, -, e1, e2⟩ := list_slice_cat36 (core.num.U32.to_le_bytes a).val (core.num.U32.to_le_bytes b).val (core.num.U32.to_le_bytes a).val (core.num.U32.to_le_bytes a).val hA hB hA hA
  have e1' : List.slice 0 4 s.val = (core.num.U32.to_le_bytes a).val := by rw [hs]; exact e1
  have e2' : List.slice 4 8 s.val = (core.num.U32.to_le_bytes b).val := by rw [hs]; exact e2
  have c1 : (0#usize ≤ 4#usize ∧ ↑4#usize ≤ s.length) := by simp [UScalar.le_equiv, hl8]
  have c2 : (4#usize ≤ 8#usize ∧ ↑8#usize ≤ s.length) := by simp [UScalar.le_equiv, hl8]
  have ar : ∀ (x : U32) (h : (core.num.U32.to_le_bytes x).val.length = (4#usize).val),
      (Array.from (core.num.U32.to_le_bytes x).val h : Array U8 4#usize) = core.num.U32.to_le_bytes x :=
    fun x h => Array.val_from _ _
  rw [if_pos c1]
  simp only [bind_ok]
  have e1'' : List.slice (↑(0#usize : Usize)) (↑(4#usize : Usize)) s.val = (core.num.U32.to_le_bytes a).val := by simpa using e1'
  have e2'' : List.slice (↑(4#usize : Usize)) (↑(8#usize : Usize)) s.val = (core.num.U32.to_le_bytes b).val := by simpa using e2'
  have hc3 : 8 ≤ s.val.length := by omega
  have hA4 : (core.num.U32.to_le_bytes a).val.length = ↑(4#usize : Usize) := by simpa using hA
  have hB4 : (core.num.U32.to_le_bytes b).val.length = ↑(4#usize : Usize) := by simpa using hB
  simp only [core.array.TryFromArrayCopySlice.try_from, Slice.length, Slice.from_val, e1'', e2'', hc3, and_self, if_true,
    hA4, hB4, dif_pos, bind_ok, ar, m31_from36]
  by_cases ha : a ≥ aspis_core.field.P <;> by_cases hb : b ≥ aspis_core.field.P <;>
    simp [ha, hb, ar, m31_from36, hB4, hc3, Slice.from_val]

theorem qm31_from36 (q : aspis_core.field.QM31) (s : Slice U8)
    (hs : s.val = ((core.num.U32.to_le_bytes q.c0.a).val ++ (core.num.U32.to_le_bytes q.c0.b).val) ++
      ((core.num.U32.to_le_bytes q.c1.a).val ++ (core.num.U32.to_le_bytes q.c1.b).val)) :
    aspis_core.field.QM31.from_le_bytes s = ok (if (q.c0.a ≥ aspis_core.field.P ∨ q.c0.b ≥ aspis_core.field.P) ∨
        (q.c1.a ≥ aspis_core.field.P ∨ q.c1.b ≥ aspis_core.field.P) then none else some q) := by
  unfold aspis_core.field.QM31.from_le_bytes
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hA : (core.num.U32.to_le_bytes q.c0.a).val.length = 4 := by simp
  have hB : (core.num.U32.to_le_bytes q.c0.b).val.length = 4 := by simp
  have hC : (core.num.U32.to_le_bytes q.c1.a).val.length = 4 := by simp
  have hD : (core.num.U32.to_le_bytes q.c1.b).val.length = 4 := by simp
  have hlen : s.val.length = 16 := by rw [hs]; simp
  obtain ⟨e1, e2, -, -⟩ := list_slice_cat36 _ _ _ _ hA hB hC hD
  have e1' : List.slice (↑(0#usize : Usize)) (↑(8#usize : Usize)) s.val =
      (core.num.U32.to_le_bytes q.c0.a).val ++ (core.num.U32.to_le_bytes q.c0.b).val := by
    rw [hs]; simpa [List.append_assoc] using e1
  have e2' : List.slice (↑(8#usize : Usize)) (↑(16#usize : Usize)) s.val =
      (core.num.U32.to_le_bytes q.c1.a).val ++ (core.num.U32.to_le_bytes q.c1.b).val := by
    rw [hs]; simpa [List.append_assoc] using e2
  have hc3 : 16 ≤ s.val.length := by omega
  have k1 := cm31_from36 q.c0.a q.c0.b (Slice.from (List.slice (↑(0#usize : Usize)) (↑(8#usize : Usize)) s.val) (by have := s.property; simp [List.slice] <;> omega))
    (by rw [Slice.from_val]; exact e1')
  have k2 := cm31_from36 q.c1.a q.c1.b (Slice.from (List.slice (↑(8#usize : Usize)) (↑(16#usize : Usize)) s.val) (by have := s.property; simp [List.slice] <;> omega))
    (by rw [Slice.from_val]; exact e2')
  have hc8 : (8 : Nat) ≤ s.val.length := by omega
  have cc1 : ((0#usize : Usize) ≤ 8#usize ∧ (8#usize : Usize).val ≤ s.val.length) := ⟨by decide, by simpa using hc8⟩
  have cc2 : ((8#usize : Usize) ≤ 16#usize ∧ (16#usize : Usize).val ≤ s.val.length) := ⟨by decide, by simpa using hc3⟩
  rw [if_pos cc1]
  simp only [bind_ok]
  rw [k1]
  simp only [bind_ok]
  by_cases h0 : q.c0.a ≥ aspis_core.field.P ∨ q.c0.b ≥ aspis_core.field.P
  · rw [if_pos h0, if_pos (Or.inl h0)]
  · rw [if_neg h0]
    simp only []
    rw [if_pos cc2]
    simp only [bind_ok]
    rw [k2]
    simp only [bind_ok]
    by_cases h1 : q.c1.a ≥ aspis_core.field.P ∨ q.c1.b ≥ aspis_core.field.P
    · rw [if_pos h1, if_pos (Or.inr h1)]
    · rw [if_neg h1, if_neg (not_or.mpr ⟨h0, h1⟩)]

end I3
