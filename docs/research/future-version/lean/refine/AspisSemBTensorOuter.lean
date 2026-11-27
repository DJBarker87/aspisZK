import AspisSemBTensorInner
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

def semBTensorGroupOffset : Fin 5 → Nat := ![0,9,15,26,30]

theorem semB_tensor_group_offsets (j : Fin 5) :
    (arrayAt COPY_GROUP_LOCAL_GROUP_OFFSETS ⟨j.val,by have := j.isLt; scalar_tac⟩).val=semBTensorGroupOffset j := by
  fin_cases j <;> decide +kernel

theorem semB_tensor_group_bound (j : Fin 5) : semBTensorGroupOffset j≤30 := by
  fin_cases j <;> decide +kernel

noncomputable def semBTensorValueGroup (s : Selectors) (j : Fin 4) : QM31Exact :=
  semBRange (fun k => semBTensorTag s k*semBTensorLow s k)
    (semBTensorGroupOffset ⟨j.val,by omega⟩) (semBTensorGroupOffset ⟨j.val+1,by omega⟩)

def semBTensorWeightGroup (scratch : Slice aspis_core.field.QM31) (s : Selectors) (j : Fin 4) : QM31Exact :=
  semBRange (fun k => semBScratchAbs scratch (30+k)*semBTensorLow s k)
    (semBTensorGroupOffset ⟨j.val,by omega⟩) (semBTensorGroupOffset ⟨j.val+1,by omega⟩)

/-- Four-group native tensor finish, retaining arbitrary canonical initial arrays. -/
theorem semB_tensor_outer (scratch : Slice aspis_core.field.QM31) (s : Selectors)
    (values weights : Array aspis_core.field.QM31 4#usize) (group : Usize)
    (hs : 103≤scratch.val.length)
    (cv : ∀ j, CanonQM31 (arrayAt values j)) (cw : ∀ j, CanonQM31 (arrayAt weights j))
    (cs : ∀ j : Fin scratch.val.length, CanonQM31 scratch.val[j.val])
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out, finish_selector_tensor_basis_loop0 scratch s values weights group=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out.1 j)) ∧ (∀ j, CanonQM31 (arrayAt out.2 j)) ∧
      (∀ j, absQM31 (arrayAt out.1 j)=absQM31 (arrayAt values j)+if group.val≤j.val then semBTensorValueGroup s j else 0) ∧
      (∀ j, absQM31 (arrayAt out.2 j)=absQM31 (arrayAt weights j)+if group.val≤j.val then semBTensorWeightGroup scratch s j else 0) := by
  have hlen : (Slice.len (Array.to_slice values)).val=4 := by simp [Slice.len]
  by_cases hg : group.val<4
  · let next := Usize.wrapping_add group 1#usize
    have en : next.val=group.val+1 := semB_add_table _ _ (by scalar_tac)
    let stop := arrayAt COPY_GROUP_LOCAL_GROUP_OFFSETS ⟨next.val,by rw [en]; scalar_tac⟩
    let start := arrayAt COPY_GROUP_LOCAL_GROUP_OFFSETS ⟨group.val,by scalar_tac⟩
    have estop : stop.val=semBTensorGroupOffset ⟨group.val+1,by omega⟩ := by
      dsimp only [stop]
      rw [semB_tensor_group_offsets ⟨next.val,by rw [en]; omega⟩]
      congr 1; exact Fin.ext en
    have estart : start.val=semBTensorGroupOffset ⟨group.val,by omega⟩ := semB_tensor_group_offsets ⟨group.val,by omega⟩
    obtain ⟨a,ha,ca1,ca2,ea1,ea2⟩ := semB_tensor_inner scratch s values weights group stop start hg
      (by rw [estop]; exact semB_tensor_group_bound _) hs cv cw cs ch cl
    obtain ⟨out,ho,co1,co2,eo1,eo2⟩ := semB_tensor_outer scratch s a.1 a.2 next hs ca1 ca2 cs ch cl
    have step : finish_selector_tensor_basis_loop0.body scratch s values weights group=.ok (.cont (a.1,a.2,next)) := by
      simp only [finish_selector_tensor_basis_loop0.body,lift,bind_ok,
        show group<Slice.len (Array.to_slice values) from by change group.val<_ ; rw [hlen]; exact hg,ite_true,
        array_index_at COPY_GROUP_LOCAL_GROUP_OFFSETS (Usize.wrapping_add group 1#usize) (by change next.val<_ ; rw [en]; scalar_tac),
        array_index_at COPY_GROUP_LOCAL_GROUP_OFFSETS group (by scalar_tac)]
      change (do let (v,w) ← finish_selector_tensor_basis_loop0_loop0 scratch s values weights group stop start
                 .ok (ControlFlow.cont (v,w,next) : ControlFlow
                   (Array aspis_core.field.QM31 4#usize × Array aspis_core.field.QM31 4#usize × Usize)
                   (Array aspis_core.field.QM31 4#usize × Array aspis_core.field.QM31 4#usize)))=_
      rw [ha]; simp only [bind_tc_eq,bind_ok]
    refine ⟨out,?_,co1,co2,?_,?_⟩
    · unfold finish_selector_tensor_basis_loop0
      rw [loop.eq_1]
      simp only [step,bind_ok]
      exact ho
    · intro j
      rw [eo1,en,ea1]
      by_cases hn : group.val+1≤j.val
      · rw [if_pos hn,if_pos (by omega : group.val≤j.val),if_neg (by omega : ¬j.val=group.val),add_zero]
      · rw [if_neg hn]
        by_cases hj : j.val=group.val
        · rw [if_pos hj,if_pos (by omega : group.val≤j.val),add_zero,estart,estop]
          congr 1
          unfold semBTensorValueGroup
          simp only [hj]
        · rw [if_neg hj,if_neg (by omega : ¬group.val≤j.val),add_zero,add_zero]
    · intro j
      rw [eo2,en,ea2]
      by_cases hn : group.val+1≤j.val
      · rw [if_pos hn,if_pos (by omega : group.val≤j.val),if_neg (by omega : ¬j.val=group.val),add_zero]
      · rw [if_neg hn]
        by_cases hj : j.val=group.val
        · rw [if_pos hj,if_pos (by omega : group.val≤j.val),add_zero,estart,estop]
          congr 1
          unfold semBTensorWeightGroup
          simp only [hj]
        · rw [if_neg hj,if_neg (by omega : ¬group.val≤j.val),add_zero,add_zero]
  · refine ⟨(values,weights),?_,cv,cw,?_,?_⟩
    · unfold finish_selector_tensor_basis_loop0
      rw [loop.eq_1]
      simp only [finish_selector_tensor_basis_loop0.body,lift,bind_ok,
        show ¬group<Slice.len (Array.to_slice values) from by change ¬group.val<_ ; rw [hlen]; exact hg,ite_false]
    all_goals intro j; rw [if_neg (by have := j.isLt; scalar_tac),add_zero]
termination_by 4-group.val
decreasing_by rw [en]; omega

#check semB_tensor_group_offsets
#print axioms semB_tensor_group_offsets
#check semB_tensor_group_bound
#print axioms semB_tensor_group_bound
#check semB_tensor_outer
#print axioms semB_tensor_outer
end AspisRefine.Semantic
