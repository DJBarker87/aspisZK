import AspisSemanticPoseidonLocalPacked
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Packing the unchanged model matrix on the addressed four-lane block. -/
def stateGroupPack (state : Array aspis_core.field.QM31 16#usize) (g : Fin 4) : QM31Exact :=
  R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
    (stateGroupMat state g)

/-- One actual packed-group update, including every source address bound. -/
theorem state_packed_group_step (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize)
    (out : Array aspis_core.field.QM31 4#usize) (g : Usize) (hg : g.val < 4)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (ho : ∀ j, CanonQM31 (arrayAt out j)) :
    ∃ b, external_linear_packed_loop.body state out g =
        .ok (.cont (b,Usize.wrapping_add g 1#usize)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=g.val then
        stateGroupPack state ⟨g.val,hg⟩ else absQM31 (arrayAt out j)) := by
  let a := Usize.wrapping_mul 4#usize g
  have ha := (state_group_offsets g hg).1
  have h1 := (state_group_offsets g hg).2 1#usize (by decide)
  have h2 := (state_group_offsets g hg).2 2#usize (by decide)
  have h3 := (state_group_offsets g hg).2 3#usize (by decide)
  let q0 := arrayAt state ⟨a.val,by dsimp [a]; rw [ha]; scalar_tac⟩
  let q1 := arrayAt state ⟨(Usize.wrapping_add a 1#usize).val,by dsimp [a]; rw [h1]; scalar_tac⟩
  let q2 := arrayAt state ⟨(Usize.wrapping_add a 2#usize).val,by dsimp [a]; rw [h2]; scalar_tac⟩
  let q3 := arrayAt state ⟨(Usize.wrapping_add a 3#usize).val,by dsimp [a]; rw [h3]; scalar_tac⟩
  obtain ⟨r,hr,cr,er⟩ := state_external_local_packed_refines contract q0 q1 q2 q3 (hc _) (hc _) (hc _) (hc _)
  obtain ⟨b,hb,eb⟩ := state_array_update out g r (by scalar_tac)
  refine ⟨b,?_,?_,?_⟩
  · have ix0 := array_index_at state a (by dsimp [a]; rw [ha]; scalar_tac)
    have ix1 := array_index_at state (Usize.wrapping_add a 1#usize) (by dsimp [a]; rw [h1]; scalar_tac)
    have ix2 := array_index_at state (Usize.wrapping_add a 2#usize) (by dsimp [a]; rw [h2]; scalar_tac)
    have ix3 := array_index_at state (Usize.wrapping_add a 3#usize) (by dsimp [a]; rw [h3]; scalar_tac)
    simp only [external_linear_packed_loop.body,show g < 4#usize from hg,ite_true,lift,
      ← show a=Usize.wrapping_mul 4#usize g from rfl,ix0,ix1,ix2,ix3,bind_ok]
    change (do let r ← external_local_packed (Array.make _ [q0,q1,q2,q3])
               let b ← Array.update out g r
               pure (ControlFlow.cont (b,Usize.wrapping_add g 1#usize))) = _
    simp only [hr,hb,bind_tc_eq,bind_ok]
    rfl
  · intro j; rw [eb]; split_ifs; exact cr; exact ho j
  · intro j; rw [eb]; split_ifs
    · rw [er]
      unfold stateGroupPack stateGroupMat
      congr 2
      funext k
      fin_cases k <;> simp [q0,q1,q2,q3,a,ha,h1,h2,h3]
    · rfl

/-- Complete packed-group loop, with exact unchanged behavior on exhausted starts. -/
theorem state_packed_group_loop (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize)
    (out : Array aspis_core.field.QM31 4#usize) (g : Usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (ho : ∀ j, CanonQM31 (arrayAt out j)) :
    ∃ b, external_linear_packed_loop state out g = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if g.val ≤ j.val then
        stateGroupPack state ⟨j.val,by have := j.isLt; scalar_tac⟩ else absQM31 (arrayAt out j)) := by
  by_cases hg : g.val < 4
  · obtain ⟨a,ha,ca,ea⟩ := state_packed_group_step contract state out g hg hc ho
    have inc := state_small_increment g (by omega)
    obtain ⟨b,hb,cb,eb⟩ := state_packed_group_loop contract state a (Usize.wrapping_add g 1#usize) hc ca
    refine ⟨b,?_,cb,?_⟩
    · unfold external_linear_packed_loop; rw [loop.eq_1]
      simp only [uncurry,ha,bind_ok]; exact hb
    · intro j
      rw [eb,inc]
      by_cases hn : g.val+1 ≤ j.val
      · simp only [if_pos hn,if_pos (by omega : g.val ≤ j.val)]
      · rw [if_neg hn,ea]
        by_cases he : j.val=g.val
        · simp only [if_pos he,if_pos (by omega : g.val ≤ j.val)]
          congr 1; exact Fin.ext he.symm
        · simp only [if_neg he,if_neg (by omega : ¬g.val ≤ j.val)]
  · refine ⟨out,?_,ho,?_⟩
    · unfold external_linear_packed_loop; rw [loop.eq_1]
      simp only [external_linear_packed_loop.body,uncurry,show ¬g < 4#usize from hg,ite_false,bind_ok]
    · intro j
      have hj : j.val < 4 := by have := j.isLt; scalar_tac
      simp only [if_neg (by omega : ¬g.val ≤ j.val)]
termination_by 4-g.val
decreasing_by have := state_small_increment g (by omega); omega

#print axioms state_packed_group_step
#print axioms state_packed_group_loop
end AspisRefine.Semantic
