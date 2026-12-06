import ColumnShape36f
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

theorem cm31_write_exists36 (c : aspis_core.field.CM31) (out : Slice U8) (hl : out.val.length = 8) :
    ∃ s', aspis_core.field.CM31.write_le_bytes c out = ok s' := by
  unfold aspis_core.field.CM31.write_le_bytes
  simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    aspis_core.field.M31.to_le_bytes, core.slice.Slice.copy_from_slice, lift, bind_ok]
  have hl' : out.length = 8 := hl
  have hA : (core.num.U32.to_le_bytes c.a).val.length = 4 := by simp
  have hB : (core.num.U32.to_le_bytes c.b).val.length = 4 := by simp
  simp [Slice.length, Slice.len, hl, UScalar.le_equiv, Array.to_slice]
  obtain ⟨hc1, hc2⟩ := setslice_cat36 out.val _ _ hl hA hB
  split
  · simp only [bind_ok]; exact ⟨_, rfl⟩
  · rename_i hne
    exfalso
    apply hne
    apply UScalar.eq_of_val_eq
    simpa using hc2

theorem bind_ok_of36 {α β : Type} (m : Result α) (f : α → Result β) (a : α) (b : β) (hm : m = ok a)
    (hf : f a = ok b) : (m >>= f) = ok b := by simp [hm, hf]

theorem bind_exists36 {α β : Type} (m : Result α) (f : α → Result β) (a : α) (hm : m = ok a)
    (hf : ∃ b, f a = ok b) : ∃ b, (m >>= f) = ok b := by
  obtain ⟨b, hb⟩ := hf
  exact ⟨b, by simp [hm, hb]⟩

theorem qm31_write_exists36 (q : aspis_core.field.QM31) (out : Slice U8) (hl : out.val.length = 16) :
    ∃ s', aspis_core.field.QM31.write_le_bytes q out = ok s' := by
  unfold aspis_core.field.QM31.write_le_bytes
  simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  have hl' : out.length = 16 := hl
  have c1 : (0#usize ≤ 8#usize ∧ ↑8#usize ≤ out.length) := by simp [UScalar.le_equiv, hl']
  rw [if_pos c1]
  simp only [bind_ok]
  have hsl : (Slice.from (List.slice (↑(0#usize : Usize)) (↑(8#usize : Usize)) out.val) (by simp)).val.length = 8 := by
    simp [Slice.from_val, List.slice, hl]
  obtain ⟨s1, hs1⟩ := cm31_write_exists36 q.c0 _ hsl
  have e1 := cm31_write36 _ _ _ hsl hs1
  have l1 : s1.val.length = 8 := by rw [e1]; simp
  have c2 : (8#usize ≤ 16#usize ∧ ↑16#usize ≤ (Slice.from ((out.val).setSlice! (↑(0#usize : Usize)) s1.val) (by simp)).length) := by
    simp [UScalar.le_equiv, Slice.length, Slice.from_val, hl, l1, List.length_setSlice!]
  have hY : (Slice.from ((out.val).setSlice! (↑(0#usize : Usize)) s1.val) (by simp)).val.length = 16 := by
    simp [Slice.from_val, List.length_setSlice!, hl, l1]
  obtain ⟨s3, hs3⟩ := cm31_write_exists36 q.c1
    (Slice.from (List.slice (↑(8#usize : Usize)) (↑(16#usize : Usize))
      (Slice.from ((out.val).setSlice! (↑(0#usize : Usize)) s1.val) (by simp)).val)
      (by have := (Slice.from ((out.val).setSlice! (↑(0#usize : Usize)) s1.val) (by simp)).property
          simp [List.slice] <;> omega))
    (by simp [Slice.from_val, List.slice, hY] <;> omega)
  refine bind_exists36 _ _ s1 hs1 ?_
  beta_reduce
  rw [if_pos c2]
  simp only [bind_ok]
  exact bind_exists36 _ _ s3 hs3 ⟨_, rfl⟩

theorem not_ge_of_canon36 (v : aspis_core.field.M31) (h : CanonM31 v) : ¬ v ≥ aspis_core.field.P := by
  unfold CanonM31 at h
  simp only [ge_iff_le, UScalar.le_equiv, not_le]
  simpa [aspis_core.field.P, P] using h

/-- Converse of `qm31_noncanonical_false36`: a canonical `QM31` passes the emitted round-trip test (the test returns `false`). -/
theorem qm31_noncanonical_of_canon36 (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    host_semantic.qm31_noncanonical x = ok false := by
  have hl : (Array.to_slice (Array.repeat 16#usize 0#u8)).val.length = 16 := by simp [Array.val_to_slice]
  obtain ⟨s1, hs1⟩ := qm31_write_exists36 x _ hl
  have e1 := qm31_write36 x _ s1 hl hs1
  have l1 : s1.val.length = 16 := by rw [e1]; simp
  have hv : (Array.to_slice (Array.from_slice (Array.repeat 16#usize 0#u8) s1)).val = s1.val := by
    simp [Array.val_to_slice, Array.from_slice_val, l1]
  have k := qm31_from36 x _ (by rw [hv]; exact e1)
  have hc : ¬ ((x.c0.a ≥ aspis_core.field.P ∨ x.c0.b ≥ aspis_core.field.P) ∨
      (x.c1.a ≥ aspis_core.field.P ∨ x.c1.b ≥ aspis_core.field.P)) := by
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := hx
    simp only [not_or]
    exact ⟨⟨not_ge_of_canon36 _ a, not_ge_of_canon36 _ b⟩, ⟨not_ge_of_canon36 _ c, not_ge_of_canon36 _ d⟩⟩
  rw [if_neg hc] at k
  unfold host_semantic.qm31_noncanonical
  simp only [lift, bind_ok, Array.to_slice_mut]
  exact bind_ok_of36 _ _ s1 _ hs1 (bind_ok_of36 _ _ _ _ k rfl)

#print axioms qm31_noncanonical_of_canon36
end I3
