import AspisSemBCopyPatternData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBPatternId semBPatternOffset semBPatternTerm semBPatternRange

/-- One complete bounded group of the actual pattern finish. The coordinate
entry may be exhausted; the source loop's exit is included. -/
theorem semB_copy_pattern_inner (values : Array aspis_core.field.QM31 4#usize)
    (selectors : Array aspis_core.field.QM31 26#usize) (patterns : Array aspis_core.field.QM31 14#usize)
    (group coordinate : Usize) (hg : group.val<4)
    (cv : ∀ j, CanonQM31 (arrayAt values j)) (cs : ∀ j, CanonQM31 (arrayAt selectors j))
    (cp : ∀ j, CanonQM31 (arrayAt patterns j)) :
    ∃ out, finish_pattern_basis_values_loop0_loop0 values selectors patterns group coordinate=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=absQM31 (arrayAt values j)+
        if j.val=group.val then semBPatternRange selectors patterns coordinate.val
          (semBPatternOffset ⟨group.val+1,by omega⟩) else 0) := by
  let g : Fin 4 := ⟨group.val,hg⟩
  let stop := arrayAt COPY_PATTERN_GROUP_OFFSETS ⟨group.val+1,by scalar_tac⟩
  have eh : (Usize.wrapping_add group 1#usize).val=group.val+1 := semB_add group 1#usize (by scalar_tac)
  have estop : stop.val=semBPatternOffset ⟨group.val+1,by omega⟩ := semB_pattern_offsets ⟨group.val+1,by omega⟩
  have bstop : stop.val≤26 := by rw [estop]; exact (semB_pattern_group_bounds g).2
  by_cases hc : coordinate.val<stop.val
  · let pat := arrayAt COPY_PATTERN_COORDINATE_PATTERNS ⟨coordinate.val,by scalar_tac⟩
    let patIndex := core.convert.num.FromUsizeU8.from pat
    have epat : patIndex.val=(semBPatternId ⟨coordinate.val,by omega⟩).val := by
      rw [core.convert.num.FromUsizeU8.from_val_eq]
      exact semB_pattern_ids ⟨coordinate.val,by omega⟩
    have bpat : patIndex.val<14 := by rw [epat]; exact (semBPatternId _).isLt
    obtain ⟨product,hproduct,cproduct,eproduct⟩ := qm31_mul_refines
      (arrayAt patterns ⟨patIndex.val,by scalar_tac⟩)
      (arrayAt selectors ⟨coordinate.val,by scalar_tac⟩) (cp _) (cs _)
    obtain ⟨sum,hsum,csum,esum⟩ := qm31_add_refines
      (arrayAt values ⟨group.val,by scalar_tac⟩) product (cv _) cproduct
    obtain ⟨a,ha,ea⟩ := state_array_update values group sum (by scalar_tac)
    have ca : ∀ j, CanonQM31 (arrayAt a j) := by
      intro j; rw [ea]; split_ifs; exact csum; exact cv j
    let next := Usize.wrapping_add coordinate 1#usize
    have en : next.val=coordinate.val+1 := semB_add coordinate 1#usize (by scalar_tac)
    obtain ⟨out,ho,cout,eout⟩ := semB_copy_pattern_inner a selectors patterns group next hg ca cs cp
    have step : finish_pattern_basis_values_loop0_loop0.body selectors patterns group values coordinate=
        .ok (.cont (a,next)) := by
      simp only [finish_pattern_basis_values_loop0_loop0.body,lift,bind_ok,
        array_index_at COPY_PATTERN_GROUP_OFFSETS (Usize.wrapping_add group 1#usize) (by rw [eh]; scalar_tac),eh,
        show coordinate<arrayAt COPY_PATTERN_GROUP_OFFSETS ⟨group.val+1,by scalar_tac⟩ from hc,ite_true,
        array_index_at COPY_PATTERN_COORDINATE_PATTERNS coordinate (by scalar_tac),
        array_index_at values group (by scalar_tac),
        patIndex,pat,array_index_at patterns patIndex (by scalar_tac),
        array_index_at selectors coordinate (by scalar_tac),hproduct,hsum,ha]
      rfl
    refine ⟨out,?_,cout,?_⟩
    · unfold finish_pattern_basis_values_loop0_loop0
      rw [loop.eq_1]
      simp only [step,bind_ok]
      exact ho
    · intro j
      rw [eout,en,ea]
      by_cases hj : j.val=group.val
      · rw [if_pos hj,if_pos hj,esum,eproduct]
        have eterm : absQM31 (arrayAt patterns ⟨patIndex.val,by scalar_tac⟩)*
            absQM31 (arrayAt selectors ⟨coordinate.val,by scalar_tac⟩)=semBPatternTerm selectors patterns coordinate.val := by
          simp only [semBPatternTerm,dif_pos (by omega : coordinate.val<26),epat]
        rw [eterm,semB_pattern_range_step selectors patterns coordinate.val _ (by rw [←estop]; exact hc)]
        rw [show (⟨group.val,by scalar_tac⟩ : Fin (4#usize).val)=j from Fin.ext hj.symm]
        simp only [if_pos hj]
        exact add_assoc _ _ _
      · simp only [if_neg hj,add_zero]
  · refine ⟨values,?_,cv,?_⟩
    · unfold finish_pattern_basis_values_loop0_loop0
      rw [loop.eq_1]
      simp only [finish_pattern_basis_values_loop0_loop0.body,lift,bind_ok,
        array_index_at COPY_PATTERN_GROUP_OFFSETS (Usize.wrapping_add group 1#usize) (by rw [eh]; scalar_tac),eh,
        show ¬coordinate<arrayAt COPY_PATTERN_GROUP_OFFSETS ⟨group.val+1,by scalar_tac⟩ from hc,ite_false]
    · intro j
      have hn : semBPatternOffset ⟨group.val+1,by omega⟩-coordinate.val=0 := by rw [←estop]; omega
      simp only [semBPatternRange,hn,List.range'_zero,List.map_nil,List.sum_nil,ite_self,add_zero]
termination_by semBPatternOffset ⟨group.val+1,by omega⟩-coordinate.val
decreasing_by rw [en]; rw [←estop]; omega

#check semB_copy_pattern_inner
#print axioms semB_copy_pattern_inner
end AspisRefine.Semantic
