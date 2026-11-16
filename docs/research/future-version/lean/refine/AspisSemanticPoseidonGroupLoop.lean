import AspisSemanticPoseidonGroupStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Complete four-group source loop; arbitrary exhausted starts return unchanged. -/
theorem state_external_group_loop (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize) (g : Usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ b, external_linear_lazy_loop0 state g = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if g.val ≤ j.val / 4 then
        stateGroupMat state ⟨j.val/4,by have := j.isLt; scalar_tac⟩
          ⟨j.val%4,Nat.mod_lt _ (by decide)⟩ else absQM31 (arrayAt state j)) := by
  by_cases hg : g.val < 4
  · obtain ⟨a,ha,ca,ea⟩ := state_external_group_step contract state g hg hc
    have inc := state_small_increment g (by omega)
    obtain ⟨b,hb,cb,eb⟩ := state_external_group_loop contract a (Usize.wrapping_add g 1#usize) ca
    refine ⟨b,?_,cb,?_⟩
    · unfold external_linear_lazy_loop0; rw [loop.eq_1]
      simp only [uncurry,ha,bind_ok]
      exact hb
    · intro j
      have hj : j.val < 16 := by have := j.isLt; scalar_tac
      rw [eb,inc]
      by_cases hn : g.val+1 ≤ j.val/4
      · simp only [if_pos hn,if_pos (by omega : g.val ≤ j.val/4)]
        unfold stateGroupMat
        congr 1
        funext k
        rw [ea]
        have hk := k.isLt
        rw [if_neg (by simp only [Fin.val_mk]; omega)]
      · rw [if_neg hn,ea]
        by_cases he : j.val/4=g.val
        · simp only [if_pos he,if_pos (by omega : g.val ≤ j.val/4)]
          congr 1
          exact Fin.ext he.symm
        · simp only [if_neg he,if_neg (by omega : ¬g.val ≤ j.val/4)]
  · refine ⟨state,?_,hc,?_⟩
    · unfold external_linear_lazy_loop0; rw [loop.eq_1]
      simp only [external_linear_lazy_loop0.body,uncurry,
        show ¬g < 4#usize from hg,ite_false,bind_ok]
    · intro j
      have hj : j.val < 16 := by have := j.isLt; scalar_tac
      simp only [if_neg (by omega : ¬g.val ≤ j.val/4)]
termination_by 4-g.val
decreasing_by have := state_small_increment g (by omega); omega

#print axioms state_external_group_loop
end AspisRefine.Semantic
