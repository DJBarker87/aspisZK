import PartsClosure
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem vec_index_preserves {α : Type} (P : α → Prop) (v : alloc.vec.Vec α) i out
    (hv : ∀ x ∈ v.val, P x)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok out) : P out := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i x hx
    cases Result.ok_injective h
    exact hv _ (List.mem_of_getElem? hx)

theorem copy_cell_closed : CopyCellClosure := by
  intro pt c r out hc h
  rcases hc with ⟨hb, hp, ha⟩
  unfold copy_cell at h
  split at h
  · split at h
    · obtain ⟨i, _, h⟩ := bind_returns _ _ _ h
      obtain ⟨block, hh, h⟩ := bind_returns _ _ _ h
      have cb := vec_index_preserves CanonArray _ _ _ hb hh
      obtain ⟨j, _, h⟩ := bind_returns _ _ _ h
      simp only [lift, bind_ok] at h
      exact array_index_preserves CanonM _ cb _ _ h
    · split at h
      · simp only [lift, bind_ok] at h
        exact array_index_preserves CanonM _ hp _ _ h
      · simp only [lift, bind_ok] at h
        exact array_index_preserves CanonM _ ha _ _ h
  · cases Result.ok_injective h
    simp [CanonM]

#print axioms vec_index_preserves
#print axioms copy_cell_closed
end I1
