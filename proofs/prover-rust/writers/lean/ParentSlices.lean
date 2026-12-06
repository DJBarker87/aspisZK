import ParentLoops
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem list_setSlice_preserves {α : Type} (P : α → Prop) (a b : List α)
    (ha : ∀ x ∈ a, P x) (hb : ∀ x ∈ b, P x) (i : Nat) :
    ∀ x ∈ a.setSlice! i b, P x := by
  intro x hx
  simp only [List.setSlice!, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact ha x (List.mem_of_mem_take hx)
  · exact hb x (List.mem_of_mem_take hx)
  · exact ha x (List.mem_of_mem_drop hx)

theorem from_slice_preserves {n : Usize} (a : Array U32 n) (s : Slice U32)
    (ha : CanonArray a) (hs : ∀ x ∈ s.val, CanonM x) : CanonArray (Array.from_slice a s) := by
  unfold Array.from_slice
  split
  · simpa only [CanonArray, Array.from_val] using hs
  · exact ha

theorem copy_slice_preserves (s src out : Slice U32)
    (hs : ∀ x ∈ src.val, CanonM x)
    (h : core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy s src = ok out) :
    ∀ x ∈ out.val, CanonM x := by
  unfold core.slice.Slice.copy_from_slice at h
  split at h
  · have he := Result.ok_injective h
    rwa [he] at hs
  · simp at h

theorem index_mut_to_preserves {n : Usize} (a : Array U32 n) (i : Usize)
    (s : Slice U32) (back : Slice U32 → Array U32 n) (ha : CanonArray a)
    (h : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) a { «end» := i } = ok (s, back)) :
    ∀ out : Slice U32, (∀ x ∈ out.val, CanonM x) → CanonArray (back out) := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at h
  split at h
  · simp only [bind_tc_eq, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hb⟩
    intro out hout
    rw [← hb]
    apply from_slice_preserves _ _ ha
    simpa only [Slice.from_val, Array.to_slice] using
      list_setSlice_preserves CanonM a.val out.val ha hout 0
  · simp at h

theorem index_mut_from_preserves {n : Usize} (a : Array U32 n) (i : Usize)
    (s : Slice U32) (back : Slice U32 → Array U32 n) (ha : CanonArray a)
    (h : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U32)) a { start := i } = ok (s, back)) :
    ∀ out : Slice U32, (∀ x ∈ out.val, CanonM x) → CanonArray (back out) := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at h
  split at h
  · simp only [bind_tc_eq, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hb⟩
    intro out hout
    rw [← hb]
    apply from_slice_preserves _ _ ha
    simpa only [Slice.from_val, Array.to_slice] using
      list_setSlice_preserves CanonM a.val out.val ha hout i.val
  · simp at h

#print axioms list_setSlice_preserves
#print axioms copy_slice_preserves
#print axioms index_mut_to_preserves
#print axioms index_mut_from_preserves
end I1
