import AspisSemBTagReduce
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- Symbolic partition of a dot at an arbitrary chunk boundary. -/
theorem semB_tag_suffix_split (s : Selectors) (j : Fin 4) (a b c : Nat)
    (hab : a≤b) (hbc : b≤c) :
    semBTagRawSuffix s j a c=semBTagRawSuffix s j a b+semBTagRawSuffix s j b c := by
  have h : c-a=(b-a)+(c-b) := by omega
  have e : a+(b-a)=b := by omega
  unfold semBTagRawSuffix
  rw [h,←List.range'_append,List.map_append,List.sum_append,one_mul,e]

/-- Complete outer chunk/reduce loop over any bounded subrange of the frozen
272-entry registry. Each four-term natural sum is reduced before the next chunk. -/
theorem semB_tag_dot_loop (selectors : Selectors)
    (output : Array aspis_core.field.M31 4#usize) (index stop : Usize)
    (hi : index.val≤stop.val) (he : stop.val≤272)
    (cs : ∀ j, CanonQM31 (arrayAt selectors.high j))
    (co : ∀ j, CanonM31 (arrayAt output j)) :
    ∃ out, copy_tag_coordinate_dot_loop0 selectors output index stop=.ok out ∧
      (∀ j, CanonM31 (arrayAt out j)) ∧
      ∀ j, absM31 (arrayAt out j)=absM31 (arrayAt output j)+
        (semBTagRawSuffix selectors j index.val stop.val : M31Exact) := by
  by_cases h : index.val<stop.val
  · let step := Usize.wrapping_add index 4#usize
    have es : step.val=index.val+4 := semB_add_table _ _ (by scalar_tac)
    let next := if stop<step then stop else step
    have hmin : core.cmp.min core.cmp.OrdUsize step stop=.ok next := by rfl
    have en : next.val=min (index.val+4) stop.val := by
      dsimp only [next]
      split_ifs with hh
      · change stop.val<step.val at hh
        exact (Nat.min_eq_right (by rw [←es]; omega)).symm
      · change ¬stop.val<step.val at hh
        rw [es]; exact (Nat.min_eq_left (by omega)).symm
    have bn : next.val≤stop.val ∧ index.val<next.val ∧ next.val-index.val≤4 := by rw [en]; omega
    let raw := Array.repeat 4#usize 0#u64
    have br : ∀ j, (arrayAt raw j).val≤0*2147483646^2 := by
      intro j; rw [show arrayAt raw j=0#u64 from semB_repeat_at _ _ _]; scalar_tac
    obtain ⟨raw1,hr1,er1,br1⟩ := semB_tag_raw_loop selectors index next raw 0 (by omega) (by omega) (by omega) cs br
    obtain ⟨a,ha,ca,ea⟩ := semB_tag_reduce_loop output raw1 0#usize co
    obtain ⟨out,ho,cout,eo⟩ := semB_tag_dot_loop selectors a next stop bn.1 he cs ca
    dsimp only [step] at hmin
    dsimp only [raw] at hr1
    have body : copy_tag_coordinate_dot_loop0.body stop selectors output index=.ok (.cont (selectors,a,next)) := by
      simp! only [copy_tag_coordinate_dot_loop0.body,show index<stop from h,ite_true,lift,bind_ok,
        hmin,hr1,ha]
    refine ⟨out,?_,cout,?_⟩
    · unfold copy_tag_coordinate_dot_loop0
      rw [loop.eq_1]
      simp only [body,bind_ok]
      exact ho
    · intro j
      rw [eo,ea,if_pos (by scalar_tac : (0#usize).val≤j.val),er1]
      have rz : (arrayAt raw j).val=0 := by rw [show arrayAt raw j=0#u64 from semB_repeat_at _ _ _]; scalar_tac
      rw [rz,Nat.zero_add,semB_tag_suffix_split selectors j index.val next.val stop.val (by omega) bn.1,Nat.cast_add,add_assoc]
  · have hz : stop.val-index.val=0 := by omega
    refine ⟨output,?_,co,?_⟩
    · unfold copy_tag_coordinate_dot_loop0
      rw [loop.eq_1]
      simp! only [copy_tag_coordinate_dot_loop0.body,show ¬index<stop from h,ite_false,bind_ok]
    · intro j
      simp only [semBTagRawSuffix,hz,List.range'_zero,List.map_nil,List.sum_nil,Nat.cast_zero,add_zero]
termination_by stop.val-index.val
decreasing_by
  change stop.val-next.val<stop.val-index.val
  omega

#check semB_tag_suffix_split
#print axioms semB_tag_suffix_split
#check semB_tag_dot_loop
#print axioms semB_tag_dot_loop
end AspisRefine.Semantic
