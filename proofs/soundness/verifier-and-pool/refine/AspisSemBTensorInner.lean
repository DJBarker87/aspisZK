import AspisSemBTensorRange
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBGroupKey semBTagDotValue

noncomputable def semBTensorTag (s : Selectors) (n : Nat) : QM31Exact :=
  if h : n<30 then semBTagDotValue s ⟨n,h⟩ else 0

def semBTensorLow (s : Selectors) (n : Nat) : QM31Exact :=
  if h : n<30 then absQM31 (arrayAt s.low (semBGroupKey ⟨n,h⟩).2) else 0

/-- The complete native batched inner loop, including exhausted coordinates.
The bound on end discharges both wrapping sites and every table read. -/
theorem semB_tensor_inner (scratch : Slice aspis_core.field.QM31) (s : Selectors)
    (values weights : Array aspis_core.field.QM31 4#usize) (group stop coordinate : Usize)
    (hg : group.val<4) (he : stop.val≤30) (hs : 103≤scratch.val.length)
    (cv : ∀ j, CanonQM31 (arrayAt values j)) (cw : ∀ j, CanonQM31 (arrayAt weights j))
    (cs : ∀ j : Fin scratch.val.length, CanonQM31 scratch.val[j.val])
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out, finish_selector_tensor_basis_loop0_loop0 scratch s values weights group stop coordinate=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out.1 j)) ∧ (∀ j, CanonQM31 (arrayAt out.2 j)) ∧
      (∀ j, absQM31 (arrayAt out.1 j)=absQM31 (arrayAt values j)+
        if j.val=group.val then semBRange (fun k => semBTensorTag s k*semBTensorLow s k) coordinate.val stop.val else 0) ∧
      (∀ j, absQM31 (arrayAt out.2 j)=absQM31 (arrayAt weights j)+
        if j.val=group.val then semBRange (fun k => semBScratchAbs scratch (30+k)*semBTensorLow s k) coordinate.val stop.val else 0) := by
  by_cases hc : coordinate.val<stop.val
  · let remaining := Usize.wrapping_sub stop coordinate
    have er : remaining.val=stop.val-coordinate.val := by
      rw [Usize.wrapping_sub_val_eq]
      have hw : 30<UScalar.size UScalarTy.Usize := by
        rw [UScalar.size_def]
        change 30<2^System.Platform.numBits
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      rw [show stop.val+(UScalar.size UScalarTy.Usize-coordinate.val)=
        UScalar.size UScalarTy.Usize+(stop.val-coordinate.val) from by omega]
      simp only [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : stop.val-coordinate.val<UScalar.size UScalarTy.Usize)]
    let count := if remaining<4#usize then remaining else 4#usize
    have emin : core.cmp.min core.cmp.OrdUsize 4#usize remaining=.ok count := by rfl
    have ec : count.val=min 4 (stop.val-coordinate.val) := by
      dsimp only [count]
      split_ifs with h
      · change remaining.val<4 at h
        rw [er]
        exact (Nat.min_eq_right (by omega)).symm
      · change ¬remaining.val<4 at h
        change 4=min 4 (stop.val-coordinate.val)
        exact (Nat.min_eq_left (by omega)).symm
    have bc : 1≤count.val ∧ count.val≤4 := by rw [ec]; omega
    have be : coordinate.val+count.val≤stop.val := by rw [ec]; omega
    obtain ⟨tags,ht,ct,et⟩ := semB_tensor_tags s scratch coordinate count (by omega) ch
    obtain ⟨ws,hw,cws,ews⟩ := semB_tensor_weights scratch coordinate count (by omega) hs cs
    obtain ⟨lows,hl,cls,els⟩ := semB_tensor_lows s coordinate count (by omega) cl
    have et' : ∀ j, absQM31 (arrayAt tags j)=if j.val<count.val then semBTensorTag s (coordinate.val+j.val) else 0 := by
      intro j; rw [et]; by_cases h : j.val<count.val
      · simp only [dif_pos h,if_pos h,semBTensorTag,dif_pos (by omega : coordinate.val+j.val<30)]
      · simp only [dif_neg h,if_neg h]
    have el' : ∀ j, absQM31 (arrayAt lows j)=if j.val<count.val then semBTensorLow s (coordinate.val+j.val) else 0 := by
      intro j; rw [els]; by_cases h : j.val<count.val
      · simp only [dif_pos h,if_pos h,semBTensorLow,dif_pos (by omega : coordinate.val+j.val<30)]
      · simp only [dif_neg h,if_neg h]
    obtain ⟨tv,htv,ctv,etv⟩ := SemBFact_qm31_sum_products_up_to4 tags lows count bc ct cls
    rw [semB_dot_window tags lows (semBTensorTag s) (semBTensorLow s) coordinate.val count.val bc et' el'] at etv
    obtain ⟨wv,hwv,cwv,ewv⟩ := SemBFact_qm31_sum_products_up_to4 ws lows count bc cws cls
    have ew' : ∀ j, absQM31 (arrayAt ws j)=if j.val<count.val then semBScratchAbs scratch (30+(coordinate.val+j.val)) else 0 := by
      intro j; simpa only [Nat.add_assoc] using ews j
    rw [semB_dot_window ws lows (fun k => semBScratchAbs scratch (30+k)) (semBTensorLow s) coordinate.val count.val bc ew' el'] at ewv
    obtain ⟨v,hv,cvv,ev⟩ := qm31_add_refines (arrayAt values ⟨group.val,by scalar_tac⟩) tv (cv _) ctv
    obtain ⟨w,hw0,cww,ew⟩ := qm31_add_refines (arrayAt weights ⟨group.val,by scalar_tac⟩) wv (cw _) cwv
    obtain ⟨vs,hvs,evs⟩ := state_array_update values group v (by scalar_tac)
    obtain ⟨ww,hww,eww⟩ := state_array_update weights group w (by scalar_tac)
    have cvs : ∀ j, CanonQM31 (arrayAt vs j) := by intro j; rw [evs]; split_ifs; exact cvv; exact cv j
    have cwws : ∀ j, CanonQM31 (arrayAt ww j) := by intro j; rw [eww]; split_ifs; exact cww; exact cw j
    let next := Usize.wrapping_add coordinate count
    have en : next.val=coordinate.val+count.val := semB_add_table _ _ (by omega)
    obtain ⟨out,ho,co1,co2,eo1,eo2⟩ := semB_tensor_inner scratch s vs ww group stop next hg he hs cvs cwws cs ch cl
    dsimp only [remaining] at emin
    have step : finish_selector_tensor_basis_loop0_loop0.body scratch s group stop values weights coordinate=.ok (.cont (vs,ww,next)) := by
      simp only [finish_selector_tensor_basis_loop0_loop0.body,show coordinate<stop from hc,ite_true,lift,bind_ok,
        emin,ht,hw,hl,array_index_at values group (by scalar_tac),array_index_at weights group (by scalar_tac),htv,hwv,hv,hw0,hvs,hww]
      rfl
    refine ⟨out,?_,co1,co2,?_,?_⟩
    · unfold finish_selector_tensor_basis_loop0_loop0
      rw [loop.eq_1]
      simp only [step,bind_ok]
      exact ho
    · intro j
      rw [eo1,en,evs]
      by_cases hj : j.val=group.val
      · rw [if_pos hj,if_pos hj,ev,etv,semB_range_split _ _ _ _ be]
        rw [show (⟨group.val,by scalar_tac⟩ : Fin (4#usize).val)=j from Fin.ext hj.symm]
        simpa only [if_pos hj] using (add_assoc _ _ _)
      · simp only [if_neg hj,add_zero]
    · intro j
      rw [eo2,en,eww]
      by_cases hj : j.val=group.val
      · rw [if_pos hj,if_pos hj,ew,ewv,semB_range_split _ _ _ _ be]
        rw [show (⟨group.val,by scalar_tac⟩ : Fin (4#usize).val)=j from Fin.ext hj.symm]
        simpa only [if_pos hj] using (add_assoc _ _ _)
      · simp only [if_neg hj,add_zero]
  · refine ⟨(values,weights),?_,cv,cw,?_,?_⟩
    · unfold finish_selector_tensor_basis_loop0_loop0
      rw [loop.eq_1]
      simp only [finish_selector_tensor_basis_loop0_loop0.body,show ¬coordinate<stop from hc,ite_false,bind_ok]
    all_goals intro j; simp only [semBRange,show stop.val-coordinate.val=0 from by omega,List.range'_zero,List.map_nil,List.sum_nil,ite_self,add_zero]
termination_by stop.val-coordinate.val
decreasing_by rw [en]; omega

#check semB_tensor_inner
#print axioms semB_tensor_inner
end AspisRefine.Semantic
