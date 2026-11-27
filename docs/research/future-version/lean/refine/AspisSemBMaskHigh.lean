import AspisSemBMaskRegistry
import AspisSemBWindow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBMaskGroup

def semBMaskHighSum (s : Selectors) (start : Nat) (j : Fin 7) : QM31Exact :=
  (((List.finRange 64).drop start).map (fun b =>
    if semBMaskGroup b=j then absQM31 (arrayAt s.high b) else 0)).sum

theorem semB_mask_high_step (s : Selectors) (start : Nat) (h : start<64) (j : Fin 7) :
    semBMaskHighSum s start j=(if semBMaskGroup ⟨start,h⟩=j then
      absQM31 (arrayAt s.high ⟨start,by scalar_tac⟩) else 0)+semBMaskHighSum s (start+1) j := by
  unfold semBMaskHighSum
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp only [List.getElem_finRange,List.map_cons,List.sum_cons]
  rfl

/-- Literal dispatch factoring, before the bounded high-array update. -/
theorem semB_mask_high_body (s : Selectors) (a : Array aspis_core.field.QM31 7#usize) (b : Usize) :
    Selectors.active_mask_basis_loop0.body s a b = (do
      let len := Slice.len (Array.to_slice constants.ACTIVE_ROW_MASKS)
      if b<len then
        let mask ← Array.index_usize constants.ACTIVE_ROW_MASKS b
        let c ← semBMaskDispatch mask
        let x ← Array.index_usize a c
        let y ← Array.index_usize s.high b
        let z ← aspis_core.field.QM31.add x y
        let out ← Array.update a c z
        .ok (.cont (out,Usize.wrapping_add b 1#usize))
      else .ok (.done (s,a))) := by
  simp only [Selectors.active_mask_basis_loop0.body,semBMaskDispatch,lift,bind_tc_eq,bind_ok]
  rfl

/-- Canonical full high-channel grouping, including the exhausted loop exit. -/
theorem semB_mask_high_loop (s : Selectors) (a : Array aspis_core.field.QM31 7#usize) (b : Usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (ca : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ out, Selectors.active_mask_basis_loop0 s a b=.ok (s,out) ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 7, absQM31 (arrayAt out j)=absQM31 (arrayAt a j)+semBMaskHighSum s b.val j) := by
  have hlen : (Slice.len (Array.to_slice constants.ACTIVE_ROW_MASKS)).val=64 := by
    simp [Slice.len]
  by_cases hb : b.val<64
  · let group := semBMaskGroup ⟨b.val,hb⟩
    let c := Usize.ofNat group.val (by have := group.isLt; scalar_tac)
    have ec : c.val=group.val := by scalar_tac
    have hdispatch := (semB_mask_registry ⟨b.val,hb⟩).1
    obtain ⟨z,hz,cz,ez⟩ := qm31_add_refines (arrayAt a ⟨group.val,by have := group.isLt; scalar_tac⟩)
      (arrayAt s.high ⟨b.val,by scalar_tac⟩) (ca _) (ch _)
    obtain ⟨a1,ha1,ea1⟩ := state_array_update a c z (by rw [ec]; have := group.isLt; scalar_tac)
    have ca1 : ∀ j, CanonQM31 (arrayAt a1 j) := by
      intro j; rw [ea1]; split_ifs; exact cz; exact ca j
    let next := Usize.wrapping_add b 1#usize
    have en : next.val=b.val+1 := semB_add b 1#usize (by scalar_tac)
    obtain ⟨out,ho,cout,eout⟩ := semB_mask_high_loop s a1 next ch ca1
    have step : Selectors.active_mask_basis_loop0.body s a b=.ok (.cont (a1,next)) := by
      rw [semB_mask_high_body]
      simp only [show b<Slice.len (Array.to_slice constants.ACTIVE_ROW_MASKS) from by
        change b.val<_ ; rw [hlen]; exact hb,ite_true,
        array_index_at constants.ACTIVE_ROW_MASKS b (by scalar_tac),hdispatch,bind_tc_eq,bind_ok]
      change (do let x ← Array.index_usize a c
                 let y ← Array.index_usize s.high b
                 let z ← aspis_core.field.QM31.add x y
                 let out ← Array.update a c z
                 Result.ok (ControlFlow.cont (out,next) : ControlFlow _ (Selectors × Array aspis_core.field.QM31 7#usize)))=_
      simp only [array_index_at a c (by rw [ec]; have := group.isLt; scalar_tac),
        array_index_at s.high b (by scalar_tac),ec,hz,ha1,bind_tc_eq,bind_ok]
    refine ⟨out,?_,cout,?_⟩
    · unfold Selectors.active_mask_basis_loop0
      rw [loop.eq_1]
      simp only [step,bind_ok]
      exact ho
    · intro j
      rw [eout,en,ea1,ec,semB_mask_high_step s b.val hb]
      by_cases hj : semBMaskGroup ⟨b.val,hb⟩=j
      · have ev : j.val=group.val := congrArg Fin.val hj.symm
        simp only [if_pos ev,if_pos hj,ez]
        rw [show (⟨group.val,by have := group.isLt; scalar_tac⟩ : Fin (7#usize).val)=j from Fin.ext ev.symm]
        exact add_assoc (absQM31 (arrayAt a j)) (absQM31 (arrayAt s.high ⟨b.val,by scalar_tac⟩)) (semBMaskHighSum s (b.val+1) j)
      · have ev : ¬j.val=group.val := by intro e; exact hj (Fin.ext e.symm)
        simp only [if_neg ev,if_neg hj,zero_add]
  · refine ⟨a,?_,ca,?_⟩
    · unfold Selectors.active_mask_basis_loop0
      rw [loop.eq_1]
      simp only [semB_mask_high_body,show ¬b<Slice.len (Array.to_slice constants.ACTIVE_ROW_MASKS) from by
        change ¬b.val<_ ; rw [hlen]; exact hb,ite_false,bind_tc_eq,bind_ok]
    · intro j
      simp only [semBMaskHighSum,List.drop_eq_nil_of_le («as»:=List.finRange 64) (by simpa using Nat.le_of_not_gt hb),
        List.map_nil,List.sum_nil,add_zero]
termination_by 64-b.val
decreasing_by rw [en]; omega

#check semB_mask_high_step
#check semB_mask_high_body
#check semB_mask_high_loop
#print axioms semB_mask_high_step
#print axioms semB_mask_high_body
#print axioms semB_mask_high_loop
end AspisRefine.Semantic
