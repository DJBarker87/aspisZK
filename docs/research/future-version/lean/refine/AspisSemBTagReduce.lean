import AspisSemBTagRawLoop
import AspisReduceRefine
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- The actual four-limb reduction/addition loop. The reducer covers arbitrary
U64 inputs; canonicality is needed only for the previous reduced output. -/
theorem semB_tag_reduce_loop (output : Array aspis_core.field.M31 4#usize)
    (raw : Array U64 4#usize) (limb : Usize)
    (co : ∀ j, CanonM31 (arrayAt output j)) :
    ∃ out, copy_tag_coordinate_dot_loop0_loop1 output raw limb=.ok out ∧
      (∀ j, CanonM31 (arrayAt out j)) ∧
      ∀ j, absM31 (arrayAt out j)=absM31 (arrayAt output j)+
        if limb.val≤j.val then ((arrayAt raw j).val : M31Exact) else 0 := by
  have hlen : (Slice.len (Array.to_slice output)).val=4 := by simp [Slice.len]
  by_cases h : limb.val<4
  · obtain ⟨reduced,hr,cr,er⟩ := m31_reduce_u64_refines (arrayAt raw ⟨limb.val,by scalar_tac⟩)
    obtain ⟨sum,hs,cs,es⟩ := m31_add_refines (arrayAt output ⟨limb.val,by scalar_tac⟩) reduced (co _) cr
    obtain ⟨a,ha,ea⟩ := state_array_update output limb sum (by scalar_tac)
    have ca : ∀ j, CanonM31 (arrayAt a j) := by
      intro j; rw [ea]; split_ifs; exact cs; exact co j
    let next := Usize.wrapping_add limb 1#usize
    have en : next.val=limb.val+1 := semB_add_table _ _ (by scalar_tac)
    obtain ⟨out,ho,cout,eo⟩ := semB_tag_reduce_loop a raw next ca
    have step : copy_tag_coordinate_dot_loop0_loop1.body raw output limb=.ok (.cont (a,next)) := by
      simp only [copy_tag_coordinate_dot_loop0_loop1.body,lift,bind_ok,
        show limb<Slice.len (Array.to_slice output) from by change limb.val<_ ; rw [hlen]; exact h,ite_true,
        array_index_at output limb (by scalar_tac),array_index_at raw limb (by scalar_tac),hr,hs,ha]
      rfl
    refine ⟨out,?_,cout,?_⟩
    · unfold copy_tag_coordinate_dot_loop0_loop1
      rw [loop.eq_1]
      simp only [step,bind_ok]
      exact ho
    · intro j
      rw [eo,ea,en]
      by_cases hj : j.val=limb.val
      · rw [if_pos hj,if_neg (by omega : ¬limb.val+1≤j.val),if_pos (by omega : limb.val≤j.val),add_zero,es,er]
        rw [show (⟨limb.val,by scalar_tac⟩ : Fin (4#usize).val)=j from Fin.ext hj.symm]
      · rw [if_neg hj]
        have e : (limb.val+1≤j.val) ↔ limb.val≤j.val := by omega
        simp only [e]
  · refine ⟨output,?_,co,?_⟩
    · unfold copy_tag_coordinate_dot_loop0_loop1
      rw [loop.eq_1]
      simp only [copy_tag_coordinate_dot_loop0_loop1.body,lift,bind_ok,
        show ¬limb<Slice.len (Array.to_slice output) from by change ¬limb.val<_ ; rw [hlen]; exact h,ite_false]
    · intro j
      have bj : j.val<4 := by have := j.isLt; scalar_tac
      rw [if_neg (by omega : ¬limb.val≤j.val),add_zero]
termination_by 4-limb.val
decreasing_by rw [en]; omega

#check semB_tag_reduce_loop
#print axioms semB_tag_reduce_loop
end AspisRefine.Semantic
