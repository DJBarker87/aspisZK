import AspisSemBLeftDigest
import AspisSemBWindow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

def semBDigestCell (high : aspis_core.field.QM31)
    (opened : Array aspis_core.field.QM31 16#usize) (expected : Array aspis_core.field.M31 8#usize)
    (j : Fin 2) : QM31Exact :=
  absQM31 high * R0P.poseidonPackingFormula
    (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
    (fun k : Fin 4 =>
      absQM31 (arrayAt opened ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩)-
      ((arrayAt expected ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩).val : QM31Exact))

theorem semB_recipient_step (high : aspis_core.field.QM31)
    (opened : Array aspis_core.field.QM31 16#usize) (expected : Array aspis_core.field.M31 8#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (a : Array aspis_core.field.QM31 2#usize)
    (g : Usize) (hg : g.val<2) (hp : PreparedInv p high)
    (co : ∀ j, CanonQM31 (arrayAt opened j)) (ce : ∀ j, CanonM31 (arrayAt expected j))
    (ca : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ b, optional_recipient_packed_selector_tensor_loop.body opened expected p a g=
        .ok (.cont (b,Usize.wrapping_add g 1#usize)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j)=if j.val=g.val then
        semBDigestCell high opened expected ⟨g.val,hg⟩ else absQM31 (arrayAt a j)) := by
  let lane := Usize.wrapping_mul 4#usize g
  have em : lane.val=4*g.val := by
    have hw : 96 < UScalar.size UScalarTy.Usize := by
      rw [UScalar.size_def]
      change 96 < 2^System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    rw [Usize.wrapping_mul_val_eq]
    simp only [show (4#usize).val=4 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  have div2 : UScalar.div aspis_statement.poseidon2.DIGEST_ELEMS 4#usize = .ok 2#usize := by
    obtain ⟨v,hv,ev⟩ := UScalar.div_spec aspis_statement.poseidon2.DIGEST_ELEMS
      (y:=4#usize) (by scalar_tac)
    have e : v=2#usize := by
      apply UScalar.val_eq_imp
      simpa [aspis_statement.poseidon2.DIGEST_ELEMS] using ev
    simpa only [e,HDiv.hDiv] using hv
  have ea0 : lane.val=4*g.val+0 := by
    simpa only [em,Nat.add_zero,show (0#usize).val=0 from by scalar_tac] using em
  have ro0 : Array.index_usize opened lane=
      .ok (arrayAt opened ⟨4*g.val+0,by scalar_tac⟩) := by
    simpa only [ea0] using array_index_at opened lane (by rw [ea0]; scalar_tac)
  have re0 : Array.index_usize expected lane=
      .ok (arrayAt expected ⟨4*g.val+0,by scalar_tac⟩) := by
    simpa only [ea0] using array_index_at expected lane (by rw [ea0]; scalar_tac)
  obtain ⟨hl0,_,cl0,el0⟩ := semB_lift (arrayAt expected ⟨4*g.val+0,by scalar_tac⟩) (ce _)
  obtain ⟨d0,hd0,cd0,ed0⟩ := qm31_sub_refines
    (arrayAt opened ⟨4*g.val+0,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨4*g.val+0,by scalar_tac⟩)) (co _) cl0
  have ea1 : (Usize.wrapping_add lane 1#usize).val=4*g.val+1 := by
    simpa only [em,Nat.add_zero,show (1#usize).val=1 from by scalar_tac] using (semB_add lane 1#usize (by rw [em]; scalar_tac))
  have ro1 : Array.index_usize opened (Usize.wrapping_add lane 1#usize)=
      .ok (arrayAt opened ⟨4*g.val+1,by scalar_tac⟩) := by
    simpa only [ea1] using array_index_at opened (Usize.wrapping_add lane 1#usize) (by rw [ea1]; scalar_tac)
  have re1 : Array.index_usize expected (Usize.wrapping_add lane 1#usize)=
      .ok (arrayAt expected ⟨4*g.val+1,by scalar_tac⟩) := by
    simpa only [ea1] using array_index_at expected (Usize.wrapping_add lane 1#usize) (by rw [ea1]; scalar_tac)
  obtain ⟨hl1,_,cl1,el1⟩ := semB_lift (arrayAt expected ⟨4*g.val+1,by scalar_tac⟩) (ce _)
  obtain ⟨d1,hd1,cd1,ed1⟩ := qm31_sub_refines
    (arrayAt opened ⟨4*g.val+1,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨4*g.val+1,by scalar_tac⟩)) (co _) cl1
  have ea2 : (Usize.wrapping_add lane 2#usize).val=4*g.val+2 := by
    simpa only [em,Nat.add_zero,show (2#usize).val=2 from by scalar_tac] using (semB_add lane 2#usize (by rw [em]; scalar_tac))
  have ro2 : Array.index_usize opened (Usize.wrapping_add lane 2#usize)=
      .ok (arrayAt opened ⟨4*g.val+2,by scalar_tac⟩) := by
    simpa only [ea2] using array_index_at opened (Usize.wrapping_add lane 2#usize) (by rw [ea2]; scalar_tac)
  have re2 : Array.index_usize expected (Usize.wrapping_add lane 2#usize)=
      .ok (arrayAt expected ⟨4*g.val+2,by scalar_tac⟩) := by
    simpa only [ea2] using array_index_at expected (Usize.wrapping_add lane 2#usize) (by rw [ea2]; scalar_tac)
  obtain ⟨hl2,_,cl2,el2⟩ := semB_lift (arrayAt expected ⟨4*g.val+2,by scalar_tac⟩) (ce _)
  obtain ⟨d2,hd2,cd2,ed2⟩ := qm31_sub_refines
    (arrayAt opened ⟨4*g.val+2,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨4*g.val+2,by scalar_tac⟩)) (co _) cl2
  have ea3 : (Usize.wrapping_add lane 3#usize).val=4*g.val+3 := by
    simpa only [em,Nat.add_zero,show (3#usize).val=3 from by scalar_tac] using (semB_add lane 3#usize (by rw [em]; scalar_tac))
  have ro3 : Array.index_usize opened (Usize.wrapping_add lane 3#usize)=
      .ok (arrayAt opened ⟨4*g.val+3,by scalar_tac⟩) := by
    simpa only [ea3] using array_index_at opened (Usize.wrapping_add lane 3#usize) (by rw [ea3]; scalar_tac)
  have re3 : Array.index_usize expected (Usize.wrapping_add lane 3#usize)=
      .ok (arrayAt expected ⟨4*g.val+3,by scalar_tac⟩) := by
    simpa only [ea3] using array_index_at expected (Usize.wrapping_add lane 3#usize) (by rw [ea3]; scalar_tac)
  obtain ⟨hl3,_,cl3,el3⟩ := semB_lift (arrayAt expected ⟨4*g.val+3,by scalar_tac⟩) (ce _)
  obtain ⟨d3,hd3,cd3,ed3⟩ := qm31_sub_refines
    (arrayAt opened ⟨4*g.val+3,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨4*g.val+3,by scalar_tac⟩)) (co _) cl3
  let lanes := Array.make 4#usize [d0,d1,d2,d3]
  have clans : ∀ x ∈ (Array.to_slice lanes).val, CanonQM31 x := by
    intro x hx
    simp only [lanes,Array.to_slice,Slice.from_val,Array.make,Array.from_val,
      List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact cd0 | exact cd1 | exact cd2 | exact cd3
  obtain ⟨q,hq,cq,eq⟩ := qm31_pack_base4_refines (Array.to_slice lanes) (by simp [lanes]) clans
  obtain ⟨r,hr,cr,er⟩ := prepared_mul_invariant_refines p high q hp cq
  obtain ⟨b,hb,eb⟩ := state_array_update a g r (by scalar_tac)
  dsimp only [lanes] at hq
  refine ⟨b,?_,?_,?_⟩
  · simp only [optional_recipient_packed_selector_tensor_loop.body,HDiv.hDiv,div2,bind_ok,
      show g<2#usize from hg,ite_true,lift,lane,ro0,re0,ro1,re1,ro2,re2,ro3,re3,
      hl0,hl1,hl2,hl3,hd0,hd1,hd2,hd3,hq,hr,hb]
  · intro j
    rw [eb]; split_ifs
    · exact cr
    · exact ca j
  · intro j
    rw [eb]
    by_cases hj : j.val=g.val
    · simp only [if_pos hj,semBDigestCell,er,eq,lanes,Array.to_slice,Slice.from_val,
        Array.make,Array.from_val,qm31PackModel,List.getElem?_cons_zero,List.getElem?_cons_succ,
        Option.getD_some,ed0,ed1,ed2,ed3,el0,el1,el2,el3,R0P.poseidonPackingFormula]
      rfl
    · simp only [if_neg hj]

#print axioms semB_recipient_step
end AspisRefine.Semantic
