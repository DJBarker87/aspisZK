import AspisSemBMaskAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBMaskLowValue

def semBMaskFinishSum (s : Selectors) (high : Array aspis_core.field.QM31 7#usize) (start : Nat) : QM31Exact :=
  (((List.finRange 7).drop start).map (fun g =>
    absQM31 (arrayAt high g)*semBMaskLowValue (absSelectors s).low g)).sum

theorem semB_mask_finish_step (s : Selectors) (high : Array aspis_core.field.QM31 7#usize)
    (start : Nat) (hs : start<7) :
    semBMaskFinishSum s high start=absQM31 (arrayAt high ⟨start,by scalar_tac⟩)*
      semBMaskLowValue (absSelectors s).low ⟨start,hs⟩+semBMaskFinishSum s high (start+1) := by
  unfold semBMaskFinishSum
  rw [List.drop_eq_getElem_cons (by simpa using hs)]
  simp only [List.getElem_finRange,List.map_cons,List.sum_cons]
  rfl

theorem semB_mask_finish_body (s : Selectors) (high : Array aspis_core.field.QM31 7#usize)
    (sum : aspis_core.field.QM31) (c : Usize) (hc : c.val<7) :
    Selectors.active_mask_basis_loop1.body s high sum c = (do
      let low ← semBMaskLowSource s ⟨c.val,hc⟩
      let h ← Array.index_usize high c
      let p ← aspis_core.field.QM31.mul h low
      let sum1 ← aspis_core.field.QM31.add sum p
      .ok (.cont (sum1,Usize.wrapping_add c 1#usize))) := by
  have hlen : (Slice.len (Array.to_slice Selectors.active_mask_basis.MASKS)).val=7 := by
    simp [Slice.len]
  simp only [Selectors.active_mask_basis_loop1.body,semBMaskLowSource,lift,bind_tc_eq,bind_ok,
    show c<Slice.len (Array.to_slice Selectors.active_mask_basis.MASKS) from by
      change c.val<_ ; rw [hlen]; exact hc,ite_true]
  rfl

/-- Complete seven-channel weighted finish, including exhaustion. -/
theorem semB_mask_finish_loop (s : Selectors) (high : Array aspis_core.field.QM31 7#usize)
    (sum : aspis_core.field.QM31) (c : Usize)
    (cl : ∀ j, CanonQM31 (arrayAt s.low j)) (ch : ∀ j, CanonQM31 (arrayAt high j)) (cs : CanonQM31 sum) :
    ∃ out, Selectors.active_mask_basis_loop1 s high sum c=.ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 sum+semBMaskFinishSum s high c.val := by
  by_cases hc : c.val<7
  · obtain ⟨low,hlow,clow,elow⟩ := semB_mask_low s ⟨c.val,hc⟩ cl
    obtain ⟨p,hp,cp,ep⟩ := qm31_mul_refines (arrayAt high ⟨c.val,by scalar_tac⟩) low (ch _) clow
    obtain ⟨sum1,hsum1,csum1,esum1⟩ := qm31_add_refines sum p cs cp
    let next := Usize.wrapping_add c 1#usize
    have en : next.val=c.val+1 := semB_add c 1#usize (by scalar_tac)
    obtain ⟨out,ho,cout,eout⟩ := semB_mask_finish_loop s high sum1 next cl ch csum1
    have step : Selectors.active_mask_basis_loop1.body s high sum c=.ok (.cont (sum1,next)) := by
      rw [semB_mask_finish_body s high sum c hc]
      simp only [hlow,array_index_at high c (by scalar_tac),hp,hsum1,bind_tc_eq,bind_ok]
      rfl
    refine ⟨out,?_,cout,?_⟩
    · unfold Selectors.active_mask_basis_loop1
      rw [loop.eq_1]
      simp only [step,bind_ok]
      exact ho
    · rw [eout,en,esum1,ep,elow,semB_mask_finish_step s high c.val hc,add_assoc]
  · refine ⟨sum,?_,cs,?_⟩
    · have hlen : (Slice.len (Array.to_slice Selectors.active_mask_basis.MASKS)).val=7 := by simp [Slice.len]
      unfold Selectors.active_mask_basis_loop1
      rw [loop.eq_1]
      simp only [Selectors.active_mask_basis_loop1.body,lift,bind_ok,
        show ¬c<Slice.len (Array.to_slice Selectors.active_mask_basis.MASKS) from by
          change ¬c.val<_ ; rw [hlen]; exact hc,ite_false]
    · simp only [semBMaskFinishSum,List.drop_eq_nil_of_le («as»:=List.finRange 7) (by simpa using Nat.le_of_not_gt hc),
        List.map_nil,List.sum_nil,add_zero]
termination_by 7-c.val
decreasing_by rw [en]; omega

#check semB_mask_finish_step
#check semB_mask_finish_body
#check semB_mask_finish_loop
#print axioms semB_mask_finish_step
#print axioms semB_mask_finish_body
#print axioms semB_mask_finish_loop
end AspisRefine.Semantic
