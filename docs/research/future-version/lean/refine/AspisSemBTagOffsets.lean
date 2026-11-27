import AspisSemBTagCountData
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBTagOffset semBTagCount

/-- Prefix-sum loop for the actual native U16 offset array, with no wrapping. -/
theorem semB_tag_offsets_loop (counts : Array U16 30#usize) (offsets : Array U16 31#usize)
    (coordinate : Usize) (hc : coordinate.val≤30)
    (hcounts : ∀ j, (arrayAt counts j).val=semBTagOffset ⟨j.val+1,by have := j.isLt; scalar_tac⟩-
      semBTagOffset ⟨j.val,by have := j.isLt; scalar_tac⟩)
    (hoff : ∀ j : Fin (31#usize).val, j.val≤coordinate.val →
      (arrayAt offsets j).val=semBTagOffset ⟨j.val,by have := j.isLt; scalar_tac⟩) :
    ∃ out, build_copy_tag_coordinate_offsets_loop1 counts offsets coordinate=.ok out ∧
      ∀ j : Fin (31#usize).val, (arrayAt out j).val=semBTagOffset ⟨j.val,by have := j.isLt; scalar_tac⟩ := by
  have hlen : (Slice.len (Array.to_slice counts)).val=30 := by simp [Slice.len]
  by_cases h : coordinate.val<30
  · let c : Fin 30 := ⟨coordinate.val,h⟩
    let next := Usize.wrapping_add coordinate 1#usize
    have en : next.val=coordinate.val+1 := semB_add_table _ _ (by scalar_tac)
    let value := U16.wrapping_add (arrayAt offsets ⟨coordinate.val,by scalar_tac⟩) (arrayAt counts ⟨coordinate.val,by scalar_tac⟩)
    have sum : (arrayAt offsets ⟨coordinate.val,by scalar_tac⟩).val+(arrayAt counts ⟨coordinate.val,by scalar_tac⟩).val=
        semBTagOffset ⟨coordinate.val+1,by omega⟩ := by
      rw [hoff _ (by change coordinate.val≤coordinate.val; omega),hcounts]
      change semBTagOffset ⟨coordinate.val,by omega⟩+(semBTagOffset ⟨coordinate.val+1,by omega⟩-semBTagOffset ⟨coordinate.val,by omega⟩)=semBTagOffset ⟨coordinate.val+1,by omega⟩
      have monotone := (semB_tag_offset_bounds c).1
      dsimp only [c] at monotone
      omega
    have ev : value.val=semBTagOffset ⟨coordinate.val+1,by omega⟩ := by
      rw [U16.wrapping_add_val_eq,sum]
      apply Nat.mod_eq_of_lt
      have hb := semB_tag_offset_upper ⟨coordinate.val+1,by omega⟩
      rw [UScalar.size_def]
      change semBTagOffset ⟨coordinate.val+1,by omega⟩<65536
      omega
    obtain ⟨a,ha,ea⟩ := state_array_update offsets next value (by rw [en]; scalar_tac)
    have ca : ∀ j : Fin (31#usize).val, j.val≤next.val →
        (arrayAt a j).val=semBTagOffset ⟨j.val,by have := j.isLt; scalar_tac⟩ := by
      intro j hj
      rw [ea]
      by_cases he : j.val=next.val
      · rw [if_pos he,ev]
        congr 1
        exact Fin.ext (by rw [en] at he; exact he.symm)
      · rw [if_neg he]
        exact hoff j (by rw [en] at hj he; omega)
    obtain ⟨out,ho,eo⟩ := semB_tag_offsets_loop counts a next (by rw [en]; omega) hcounts ca
    dsimp only [next,value] at ha
    have body : build_copy_tag_coordinate_offsets_loop1.body counts offsets coordinate=.ok (.cont (a,next)) := by
      simp only [build_copy_tag_coordinate_offsets_loop1.body,lift,bind_ok,
        show coordinate<Slice.len (Array.to_slice counts) from by change coordinate.val<_ ; rw [hlen]; exact h,ite_true,
        array_index_at offsets coordinate (by scalar_tac),array_index_at counts coordinate (by scalar_tac),ha]
      rfl
    refine ⟨out,?_,eo⟩
    unfold build_copy_tag_coordinate_offsets_loop1
    rw [loop.eq_1]
    simp only [body,bind_ok]
    exact ho
  · refine ⟨offsets,?_,?_⟩
    · unfold build_copy_tag_coordinate_offsets_loop1
      rw [loop.eq_1]
      simp only [build_copy_tag_coordinate_offsets_loop1.body,lift,bind_ok,
        show ¬coordinate<Slice.len (Array.to_slice counts) from by change ¬coordinate.val<_ ; rw [hlen]; exact h,ite_false]
    · intro j
      have hj : j.val<31 := by have := j.isLt; scalar_tac
      exact hoff j (by omega)
termination_by 30-coordinate.val
decreasing_by rw [en]; omega

/-- Complete source offset producer, using the symbolic histogram and bounded
prefix sum rather than reduction of the concrete generated loops. -/
theorem SemBFact_copy_tag_offsets :
    ∃ out, COPY_TAG_COORDINATE_OFFSETS=.ok out ∧
      ∀ j : Fin 31, (arrayAt out j).val=semBTagOffset j := by
  let counts := Array.repeat 30#usize 0#u16
  have hc : ∀ j, (arrayAt counts j).val=semBTagCount (0#usize).val j.val := by
    intro j
    simp only [counts,semB_repeat_at,show (0#usize).val=0 from by scalar_tac,semBTagCount,List.range_zero,List.map_nil,List.sum_nil]
    rfl
  obtain ⟨counts1,hcounts1,ecounts1⟩ := semB_tag_count_loop counts 0#usize hc
  have hcounts : ∀ j, (arrayAt counts1 j).val=semBTagOffset ⟨j.val+1,by have := j.isLt; scalar_tac⟩-
      semBTagOffset ⟨j.val,by have := j.isLt; scalar_tac⟩ := by
    intro j
    rw [ecounts1]
    change semBTagCount 136 j.val=_
    exact semB_tag_count_totals ⟨j.val,by have := j.isLt; scalar_tac⟩
  let offsets := Array.repeat 31#usize 0#u16
  have hoff : ∀ j : Fin (31#usize).val, j.val≤(0#usize).val →
      (arrayAt offsets j).val=semBTagOffset ⟨j.val,by have := j.isLt; scalar_tac⟩ := by
    intro j hj
    have ej : j.val=0 := by scalar_tac
    rw [show (⟨j.val,by have := j.isLt; scalar_tac⟩ : Fin 31)=0 from Fin.ext ej]
    rw [semB_repeat_at]
    change 0=semBTagOffset 0
    unfold semBTagOffset
    rfl
  obtain ⟨out,ho,eo⟩ := semB_tag_offsets_loop counts1 offsets 0#usize (by scalar_tac) hcounts hoff
  dsimp only [counts] at hcounts1
  dsimp only [offsets] at ho
  refine ⟨out,?_,?_⟩
  · simp only [COPY_TAG_COORDINATE_OFFSETS,build_copy_tag_coordinate_offsets,hcounts1,bind_ok,ho]
  · intro j
    exact eo ⟨j.val,by have := j.isLt; scalar_tac⟩

#check semB_tag_offsets_loop
#print axioms semB_tag_offsets_loop
#check SemBFact_copy_tag_offsets
#print axioms SemBFact_copy_tag_offsets
end AspisRefine.Semantic
