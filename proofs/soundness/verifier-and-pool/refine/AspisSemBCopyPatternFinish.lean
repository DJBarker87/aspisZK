import AspisSemBCopyPatternInner
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBPatternOffset semBPatternRange

def semBPatternGroupValue (selectors : Array aspis_core.field.QM31 26#usize)
    (patterns : Array aspis_core.field.QM31 14#usize) (j : Fin 4) : QM31Exact :=
  semBPatternRange selectors patterns (semBPatternOffset ⟨j.val,by omega⟩)
    (semBPatternOffset ⟨j.val+1,by omega⟩)

theorem semB_copy_pattern_outer (values : Array aspis_core.field.QM31 4#usize)
    (selectors : Array aspis_core.field.QM31 26#usize) (patterns : Array aspis_core.field.QM31 14#usize)
    (group : Usize)
    (cv : ∀ j, CanonQM31 (arrayAt values j)) (cs : ∀ j, CanonQM31 (arrayAt selectors j))
    (cp : ∀ j, CanonQM31 (arrayAt patterns j)) :
    ∃ out, finish_pattern_basis_values_loop0 values selectors patterns group=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 4, absQM31 (arrayAt out j)=absQM31 (arrayAt values j)+
        if group.val≤j.val then semBPatternGroupValue selectors patterns j else 0) := by
  by_cases hg : group.val<4
  · let start := arrayAt COPY_PATTERN_GROUP_OFFSETS ⟨group.val,by scalar_tac⟩
    have estart : start.val=semBPatternOffset ⟨group.val,by omega⟩ := semB_pattern_offsets ⟨group.val,by omega⟩
    obtain ⟨a,ha,ca,ea⟩ := semB_copy_pattern_inner values selectors patterns group start hg cv cs cp
    dsimp only [start] at ha
    let next := Usize.wrapping_add group 1#usize
    have en : next.val=group.val+1 := semB_add group 1#usize (by scalar_tac)
    obtain ⟨out,ho,cout,eout⟩ := semB_copy_pattern_outer a selectors patterns next ca cs cp
    have hlen : (Slice.len (Array.to_slice values)).val=4 := by simp [Slice.len]
    have step : finish_pattern_basis_values_loop0.body selectors patterns values group=.ok (.cont (a,next)) := by
      simp only [finish_pattern_basis_values_loop0.body,lift,bind_ok,
        show group<Slice.len (Array.to_slice values) from by change group.val<_ ; rw [hlen]; exact hg,
        ite_true,array_index_at COPY_PATTERN_GROUP_OFFSETS group (by scalar_tac),ha]
      rfl
    refine ⟨out,?_,cout,?_⟩
    · unfold finish_pattern_basis_values_loop0
      rw [loop.eq_1]
      simp only [step,bind_ok]
      exact ho
    · intro j
      rw [eout,en,ea]
      by_cases hn : group.val+1≤j.val
      · rw [if_pos hn,if_pos (by omega : group.val≤j.val),if_neg (by omega : ¬j.val=group.val),add_zero]
      · rw [if_neg hn]
        by_cases hj : j.val=group.val
        · rw [if_pos hj,if_pos (by omega : group.val≤j.val),add_zero,estart]
          congr 1
          unfold semBPatternGroupValue
          simp only [hj]
        · rw [if_neg hj,if_neg (by omega : ¬group.val≤j.val),add_zero,add_zero]
  · refine ⟨values,?_,cv,?_⟩
    · have hlen : (Slice.len (Array.to_slice values)).val=4 := by simp [Slice.len]
      unfold finish_pattern_basis_values_loop0
      rw [loop.eq_1]
      simp only [finish_pattern_basis_values_loop0.body,lift,bind_ok,
        show ¬group<Slice.len (Array.to_slice values) from by change ¬group.val<_ ; rw [hlen]; exact hg,ite_false]
    · intro j
      rw [if_neg (by have := j.isLt; omega),add_zero]
termination_by 4-group.val
decreasing_by rw [en]; omega

/-- Complete native pattern-basis finish, with actual frozen coordinate ids.
This is a source-to-coordinate-sum refinement, consumed by the tensor finish. -/
theorem SemBFact_finish_pattern_basis_values (values : Array aspis_core.field.QM31 4#usize)
    (selectors : Array aspis_core.field.QM31 26#usize) (patterns : Array aspis_core.field.QM31 14#usize)
    (cv : ∀ j, CanonQM31 (arrayAt values j)) (cs : ∀ j, CanonQM31 (arrayAt selectors j))
    (cp : ∀ j, CanonQM31 (arrayAt patterns j)) :
    ∃ out, finish_pattern_basis_values values selectors patterns=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 4, absQM31 (arrayAt out j)=absQM31 (arrayAt values j)+semBPatternGroupValue selectors patterns j) := by
  obtain ⟨out,ho,cout,eout⟩ := semB_copy_pattern_outer values selectors patterns 0#usize cv cs cp
  exact ⟨out,ho,cout,fun j => by simpa only [show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true] using eout j⟩

#check semB_copy_pattern_outer
#check SemBFact_finish_pattern_basis_values
#print axioms semB_copy_pattern_outer
#print axioms SemBFact_finish_pattern_basis_values
end AspisRefine.Semantic
