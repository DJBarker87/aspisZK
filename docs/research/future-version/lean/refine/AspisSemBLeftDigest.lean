import AspisSemBLift
import AspisPreparedInvariantRefine
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- One left-digest call, before multiplication by the common low selector.
This is the packing of the model's existing digestAddBinding residual. -/
theorem SemBFact_left_digest_packed_selector_tensor (high : aspis_core.field.QM31)
    (opened : Array aspis_core.field.QM31 16#usize) (expected : Array aspis_core.field.M31 8#usize)
    (ch : CanonQM31 high) (co : ∀ j, CanonQM31 (arrayAt opened j))
    (ce : ∀ j, CanonM31 (arrayAt expected j)) :
    ∃ out, left_digest_packed_selector_tensor high opened expected=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt out j)=absQM31 high *
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 =>
            absQM31 (arrayAt opened ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩)-
            ((arrayAt expected ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩).val : QM31Exact))) := by
  obtain ⟨p,hp,cp⟩ := prepared_new_invariant high ch
  obtain ⟨hl0,_,cl0,el0⟩ := semB_lift (arrayAt expected ⟨0,by scalar_tac⟩) (ce _)
  obtain ⟨d0,hd0,cd0,ed0⟩ := qm31_sub_refines (arrayAt opened ⟨0,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨0,by scalar_tac⟩)) (co _) cl0
  obtain ⟨hl1,_,cl1,el1⟩ := semB_lift (arrayAt expected ⟨1,by scalar_tac⟩) (ce _)
  obtain ⟨d1,hd1,cd1,ed1⟩ := qm31_sub_refines (arrayAt opened ⟨1,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨1,by scalar_tac⟩)) (co _) cl1
  obtain ⟨hl2,_,cl2,el2⟩ := semB_lift (arrayAt expected ⟨2,by scalar_tac⟩) (ce _)
  obtain ⟨d2,hd2,cd2,ed2⟩ := qm31_sub_refines (arrayAt opened ⟨2,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨2,by scalar_tac⟩)) (co _) cl2
  obtain ⟨hl3,_,cl3,el3⟩ := semB_lift (arrayAt expected ⟨3,by scalar_tac⟩) (ce _)
  obtain ⟨d3,hd3,cd3,ed3⟩ := qm31_sub_refines (arrayAt opened ⟨3,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨3,by scalar_tac⟩)) (co _) cl3
  obtain ⟨hl4,_,cl4,el4⟩ := semB_lift (arrayAt expected ⟨4,by scalar_tac⟩) (ce _)
  obtain ⟨d4,hd4,cd4,ed4⟩ := qm31_sub_refines (arrayAt opened ⟨4,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨4,by scalar_tac⟩)) (co _) cl4
  obtain ⟨hl5,_,cl5,el5⟩ := semB_lift (arrayAt expected ⟨5,by scalar_tac⟩) (ce _)
  obtain ⟨d5,hd5,cd5,ed5⟩ := qm31_sub_refines (arrayAt opened ⟨5,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨5,by scalar_tac⟩)) (co _) cl5
  obtain ⟨hl6,_,cl6,el6⟩ := semB_lift (arrayAt expected ⟨6,by scalar_tac⟩) (ce _)
  obtain ⟨d6,hd6,cd6,ed6⟩ := qm31_sub_refines (arrayAt opened ⟨6,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨6,by scalar_tac⟩)) (co _) cl6
  obtain ⟨hl7,_,cl7,el7⟩ := semB_lift (arrayAt expected ⟨7,by scalar_tac⟩) (ce _)
  obtain ⟨d7,hd7,cd7,ed7⟩ := qm31_sub_refines (arrayAt opened ⟨7,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨7,by scalar_tac⟩)) (co _) cl7
  let a0 := Array.make 4#usize [d0,d1,d2,d3]
  have ca0 : ∀ x ∈ (Array.to_slice a0).val, CanonQM31 x := by
    intro x hx
    simp only [a0,Array.to_slice,Slice.from_val,Array.make,Array.from_val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact cd0 | exact cd1 | exact cd2 | exact cd3
  obtain ⟨q0,hq0,cq0,eq0⟩ := qm31_pack_base4_refines (Array.to_slice a0) (by simp [a0]) ca0
  obtain ⟨r0,hr0,cr0,er0⟩ := prepared_mul_invariant_refines p high q0 cp cq0
  let a1 := Array.make 4#usize [d4,d5,d6,d7]
  have ca1 : ∀ x ∈ (Array.to_slice a1).val, CanonQM31 x := by
    intro x hx
    simp only [a1,Array.to_slice,Slice.from_val,Array.make,Array.from_val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact cd4 | exact cd5 | exact cd6 | exact cd7
  obtain ⟨q1,hq1,cq1,eq1⟩ := qm31_pack_base4_refines (Array.to_slice a1) (by simp [a1]) ca1
  obtain ⟨r1,hr1,cr1,er1⟩ := prepared_mul_invariant_refines p high q1 cp cq1
  let out := Array.make 2#usize [r0,r1]
  dsimp only [a0,a1] at hq0 hq1
  refine ⟨out,?_,?_,?_⟩
  · simp only [left_digest_packed_selector_tensor,hp,bind_ok,lift,
      array_index_at opened 0#usize (by scalar_tac),array_index_at opened 1#usize (by scalar_tac),array_index_at opened 2#usize (by scalar_tac),array_index_at opened 3#usize (by scalar_tac),array_index_at opened 4#usize (by scalar_tac),array_index_at opened 5#usize (by scalar_tac),array_index_at opened 6#usize (by scalar_tac),array_index_at opened 7#usize (by scalar_tac),
      array_index_at expected 0#usize (by scalar_tac),array_index_at expected 1#usize (by scalar_tac),array_index_at expected 2#usize (by scalar_tac),array_index_at expected 3#usize (by scalar_tac),array_index_at expected 4#usize (by scalar_tac),array_index_at expected 5#usize (by scalar_tac),array_index_at expected 6#usize (by scalar_tac),array_index_at expected 7#usize (by scalar_tac),
      show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,show (4#usize).val=4 from by scalar_tac,show (5#usize).val=5 from by scalar_tac,show (6#usize).val=6 from by scalar_tac,show (7#usize).val=7 from by scalar_tac,
      hl0,hd0,hl1,hd1,hl2,hd2,hl3,hd3,hl4,hd4,hl5,hd5,hl6,hd6,hl7,hd7,hq0,hr0,hq1,hr1]
    rfl
  · intro j
    have hj : j.val<2 := j.isLt
    generalize hv : j.val=k at *
    interval_cases k <;> simp only [out,arrayAt,Array.make,Array.from_val,hv,
      List.getElem_cons_zero,List.getElem_cons_succ] <;> assumption
  · intro j
    fin_cases j <;> simp only [out,arrayAt,Array.make,Array.from_val,
      List.getElem_cons_zero,List.getElem_cons_succ]
    all_goals simp only [er0,er1,eq0,eq1,a0,a1,Array.to_slice,Slice.from_val,Array.make,Array.from_val,
      qm31PackModel,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      ed0,el0,ed1,el1,ed2,el2,ed3,el3,ed4,el4,ed5,el5,ed6,el6,ed7,el7,R0P.poseidonPackingFormula]
    all_goals rfl

#print axioms SemBFact_left_digest_packed_selector_tensor
end AspisRefine.Semantic
