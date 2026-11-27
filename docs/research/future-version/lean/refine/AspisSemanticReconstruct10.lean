import AspisSemanticHorner
import R0P.Value
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The nine actual reverse-fold steps equal the unchanged literal model.
Every field operation stays symbolic and every wrapping decrement is exact. -/
theorem reconstruct10_refines (view : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt view j)) :
    ∃ out, reconstruct_10 view = .ok out ∧ CanonQM31 out ∧
      absQM31 out=R0P.valueReconstruct10 (fun j => absQM31 (arrayAt view j)) := by
  have ix0 := array_index_at view 0#usize (by scalar_tac)
  simp only [show (0#usize).val=0 from by scalar_tac] at ix0
  have ix1 := array_index_at view 1#usize (by scalar_tac)
  simp only [show (1#usize).val=1 from by scalar_tac] at ix1
  have ix2 := array_index_at view 2#usize (by scalar_tac)
  simp only [show (2#usize).val=2 from by scalar_tac] at ix2
  have ix3 := array_index_at view 3#usize (by scalar_tac)
  simp only [show (3#usize).val=3 from by scalar_tac] at ix3
  have ix4 := array_index_at view 4#usize (by scalar_tac)
  simp only [show (4#usize).val=4 from by scalar_tac] at ix4
  have ix5 := array_index_at view 5#usize (by scalar_tac)
  simp only [show (5#usize).val=5 from by scalar_tac] at ix5
  have ix6 := array_index_at view 6#usize (by scalar_tac)
  simp only [show (6#usize).val=6 from by scalar_tac] at ix6
  have ix7 := array_index_at view 7#usize (by scalar_tac)
  simp only [show (7#usize).val=7 from by scalar_tac] at ix7
  have ix8 := array_index_at view 8#usize (by scalar_tac)
  simp only [show (8#usize).val=8 from by scalar_tac] at ix8
  have ix9 := array_index_at view 9#usize (by scalar_tac)
  simp only [show (9#usize).val=9 from by scalar_tac] at ix9
  let v9 := arrayAt view ⟨9,by scalar_tac⟩
  have cv9 : CanonQM31 v9 := hc _
  obtain ⟨a8,ha8,ca8,ea8⟩ := qm31_add_refines v9 v9 cv9 cv9
  obtain ⟨v8,hv8,cv8,ev8⟩ := qm31_add_refines a8 (arrayAt view ⟨8,by scalar_tac⟩) ca8 (hc _)
  have sub9 : Usize.wrapping_sub 9#usize 1#usize=8#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  have body9 : reconstruct_10_loop.body view v9 9#usize = .ok (.cont (v8,8#usize)) := by
    simp only [reconstruct_10_loop.body,show 9#usize>0#usize from by scalar_tac,ite_true,
      lift,sub9,ha8,ix8,hv8,bind_ok]
  obtain ⟨a7,ha7,ca7,ea7⟩ := qm31_add_refines v8 v8 cv8 cv8
  obtain ⟨v7,hv7,cv7,ev7⟩ := qm31_add_refines a7 (arrayAt view ⟨7,by scalar_tac⟩) ca7 (hc _)
  have sub8 : Usize.wrapping_sub 8#usize 1#usize=7#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  have body8 : reconstruct_10_loop.body view v8 8#usize = .ok (.cont (v7,7#usize)) := by
    simp only [reconstruct_10_loop.body,show 8#usize>0#usize from by scalar_tac,ite_true,
      lift,sub8,ha7,ix7,hv7,bind_ok]
  obtain ⟨a6,ha6,ca6,ea6⟩ := qm31_add_refines v7 v7 cv7 cv7
  obtain ⟨v6,hv6,cv6,ev6⟩ := qm31_add_refines a6 (arrayAt view ⟨6,by scalar_tac⟩) ca6 (hc _)
  have sub7 : Usize.wrapping_sub 7#usize 1#usize=6#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  have body7 : reconstruct_10_loop.body view v7 7#usize = .ok (.cont (v6,6#usize)) := by
    simp only [reconstruct_10_loop.body,show 7#usize>0#usize from by scalar_tac,ite_true,
      lift,sub7,ha6,ix6,hv6,bind_ok]
  obtain ⟨a5,ha5,ca5,ea5⟩ := qm31_add_refines v6 v6 cv6 cv6
  obtain ⟨v5,hv5,cv5,ev5⟩ := qm31_add_refines a5 (arrayAt view ⟨5,by scalar_tac⟩) ca5 (hc _)
  have sub6 : Usize.wrapping_sub 6#usize 1#usize=5#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  have body6 : reconstruct_10_loop.body view v6 6#usize = .ok (.cont (v5,5#usize)) := by
    simp only [reconstruct_10_loop.body,show 6#usize>0#usize from by scalar_tac,ite_true,
      lift,sub6,ha5,ix5,hv5,bind_ok]
  obtain ⟨a4,ha4,ca4,ea4⟩ := qm31_add_refines v5 v5 cv5 cv5
  obtain ⟨v4,hv4,cv4,ev4⟩ := qm31_add_refines a4 (arrayAt view ⟨4,by scalar_tac⟩) ca4 (hc _)
  have sub5 : Usize.wrapping_sub 5#usize 1#usize=4#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  have body5 : reconstruct_10_loop.body view v5 5#usize = .ok (.cont (v4,4#usize)) := by
    simp only [reconstruct_10_loop.body,show 5#usize>0#usize from by scalar_tac,ite_true,
      lift,sub5,ha4,ix4,hv4,bind_ok]
  obtain ⟨a3,ha3,ca3,ea3⟩ := qm31_add_refines v4 v4 cv4 cv4
  obtain ⟨v3,hv3,cv3,ev3⟩ := qm31_add_refines a3 (arrayAt view ⟨3,by scalar_tac⟩) ca3 (hc _)
  have sub4 : Usize.wrapping_sub 4#usize 1#usize=3#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  have body4 : reconstruct_10_loop.body view v4 4#usize = .ok (.cont (v3,3#usize)) := by
    simp only [reconstruct_10_loop.body,show 4#usize>0#usize from by scalar_tac,ite_true,
      lift,sub4,ha3,ix3,hv3,bind_ok]
  obtain ⟨a2,ha2,ca2,ea2⟩ := qm31_add_refines v3 v3 cv3 cv3
  obtain ⟨v2,hv2,cv2,ev2⟩ := qm31_add_refines a2 (arrayAt view ⟨2,by scalar_tac⟩) ca2 (hc _)
  have sub3 : Usize.wrapping_sub 3#usize 1#usize=2#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  have body3 : reconstruct_10_loop.body view v3 3#usize = .ok (.cont (v2,2#usize)) := by
    simp only [reconstruct_10_loop.body,show 3#usize>0#usize from by scalar_tac,ite_true,
      lift,sub3,ha2,ix2,hv2,bind_ok]
  obtain ⟨a1,ha1,ca1,ea1⟩ := qm31_add_refines v2 v2 cv2 cv2
  obtain ⟨v1,hv1,cv1,ev1⟩ := qm31_add_refines a1 (arrayAt view ⟨1,by scalar_tac⟩) ca1 (hc _)
  have sub2 : Usize.wrapping_sub 2#usize 1#usize=1#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  have body2 : reconstruct_10_loop.body view v2 2#usize = .ok (.cont (v1,1#usize)) := by
    simp only [reconstruct_10_loop.body,show 2#usize>0#usize from by scalar_tac,ite_true,
      lift,sub2,ha1,ix1,hv1,bind_ok]
  obtain ⟨a0,ha0,ca0,ea0⟩ := qm31_add_refines v1 v1 cv1 cv1
  obtain ⟨v0,hv0,cv0,ev0⟩ := qm31_add_refines a0 (arrayAt view ⟨0,by scalar_tac⟩) ca0 (hc _)
  have sub1 : Usize.wrapping_sub 1#usize 1#usize=0#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  have body1 : reconstruct_10_loop.body view v1 1#usize = .ok (.cont (v0,0#usize)) := by
    simp only [reconstruct_10_loop.body,show 1#usize>0#usize from by scalar_tac,ite_true,
      lift,sub1,ha0,ix0,hv0,bind_ok]
  have body0 : reconstruct_10_loop.body view v0 0#usize = .ok (.done v0) := by
    simp only [reconstruct_10_loop.body,show ¬0#usize>0#usize from by scalar_tac,ite_false]
  dsimp only [v9] at *
  refine ⟨v0,?_,cv0,?_⟩
  · simp only [reconstruct_10,ix9,bind_ok]
    unfold reconstruct_10_loop
    rw [loop.eq_1]
    simp only [uncurry,body9,bind_ok]
    rw [loop.eq_1]
    simp only [uncurry,body8,bind_ok]
    rw [loop.eq_1]
    simp only [uncurry,body7,bind_ok]
    rw [loop.eq_1]
    simp only [uncurry,body6,bind_ok]
    rw [loop.eq_1]
    simp only [uncurry,body5,bind_ok]
    rw [loop.eq_1]
    simp only [uncurry,body4,bind_ok]
    rw [loop.eq_1]
    simp only [uncurry,body3,bind_ok]
    rw [loop.eq_1]
    simp only [uncurry,body2,bind_ok]
    rw [loop.eq_1]
    simp only [uncurry,body1,bind_ok]
    rw [loop.eq_1]
    simp only [uncurry,body0,bind_ok]
  · simp only [R0P.valueReconstruct10,ev0,ea0,ev1,ea1,ev2,ea2,ev3,ea3,ev4,ea4,ev5,ea5,ev6,ea6,ev7,ea7,ev8,ea8]
    rfl

#print axioms reconstruct10_refines
end AspisRefine.Semantic
