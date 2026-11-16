import AspisSemBLeftDigest
import AspisSemBOffsets
import AspisSemanticModelInputs
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
/-- Literal zero-bit branch after its table read. -/
def semBRightSource (expected : Array aspis_core.field.M31 8#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : aspis_core.field.QM31) :
    Result (Array aspis_core.field.QM31 2#usize) := do
  let prepared_high ← aspis_core.field.PreparedQm31Multiplier.new high
  let q ← Array.index_usize opened aspis_statement.poseidon2.RATE
  let m ← Array.index_usize expected 0#usize
  let q1 ← aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 m
  let q2 ← aspis_core.field.QM31.sub q q1
  let i3 ←
    lift (Std.Usize.wrapping_add aspis_statement.poseidon2.RATE 1#usize)
  let q3 ← Array.index_usize opened i3
  let m1 ← Array.index_usize expected 1#usize
  let q4 ←
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 m1
  let q5 ← aspis_core.field.QM31.sub q3 q4
  let i4 ←
    lift (Std.Usize.wrapping_add aspis_statement.poseidon2.RATE 2#usize)
  let q6 ← Array.index_usize opened i4
  let m2 ← Array.index_usize expected 2#usize
  let q7 ←
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 m2
  let q8 ← aspis_core.field.QM31.sub q6 q7
  let i5 ←
    lift (Std.Usize.wrapping_add aspis_statement.poseidon2.RATE 3#usize)
  let q9 ← Array.index_usize opened i5
  let m3 ← Array.index_usize expected 3#usize
  let q10 ←
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 m3
  let q11 ← aspis_core.field.QM31.sub q9 q10
  let i6 ←
    lift (Std.Usize.wrapping_add aspis_statement.poseidon2.RATE 4#usize)
  let q12 ← Array.index_usize opened i6
  let m4 ← Array.index_usize expected 4#usize
  let q13 ←
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 m4
  let q14 ← aspis_core.field.QM31.sub q12 q13
  let i7 ←
    lift (Std.Usize.wrapping_add aspis_statement.poseidon2.RATE 5#usize)
  let q15 ← Array.index_usize opened i7
  let m5 ← Array.index_usize expected 5#usize
  let q16 ←
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 m5
  let q17 ← aspis_core.field.QM31.sub q15 q16
  let i8 ←
    lift (Std.Usize.wrapping_add aspis_statement.poseidon2.RATE 6#usize)
  let q18 ← Array.index_usize opened i8
  let m6 ← Array.index_usize expected 6#usize
  let q19 ←
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 m6
  let q20 ← aspis_core.field.QM31.sub q18 q19
  let i9 ←
    lift (Std.Usize.wrapping_add aspis_statement.poseidon2.RATE 7#usize)
  let q21 ← Array.index_usize opened i9
  let m7 ← Array.index_usize expected 7#usize
  let m8 ←
    aspis_core.field.M31.add m7
      aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
  let q22 ←
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 m8
  let q23 ← aspis_core.field.QM31.sub q21 q22
  let s ← lift (Array.to_slice (Array.make 4#usize [ q2, q5, q8, q11 ]))
  let q24 ← aspis_core.field.qm31_pack_base4 s
  let q25 ← aspis_core.field.PreparedQm31Multiplier.mul prepared_high q24
  let s1 ←
    lift (Array.to_slice (Array.make 4#usize [ q14, q17, q20, q23 ]))
  let q26 ← aspis_core.field.qm31_pack_base4 s1
  let q27 ← aspis_core.field.PreparedQm31Multiplier.mul prepared_high q26
  .ok (Array.make 2#usize [q25,q27])

theorem semB_right_digest (high : aspis_core.field.QM31)
    (opened : Array aspis_core.field.QM31 16#usize) (expected : Array aspis_core.field.M31 8#usize)
    (ch : CanonQM31 high) (co : ∀ j, CanonQM31 (arrayAt opened j))
    (ce : ∀ j, CanonM31 (arrayAt expected j)) :
    ∃ out, semBRightSource expected opened high=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt out j)=absQM31 high *
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 =>
            absQM31 (arrayAt opened ⟨8+(4*j.val+k.val),by have := j.isLt; have := k.isLt; scalar_tac⟩)-
            (if (4*j.val+k.val)=7 then
              ((arrayAt expected ⟨7,by scalar_tac⟩).val : QM31Exact)+
                (aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val : QM31Exact)
            else ((arrayAt expected ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩).val : QM31Exact)))) := by
  obtain ⟨p,hp,cp⟩ := prepared_new_invariant high ch
  obtain ⟨hl0,_,cl0,el0⟩ := semB_lift (arrayAt expected ⟨0,by scalar_tac⟩) (ce _)
  obtain ⟨d0,hd0,cd0,ed0⟩ := qm31_sub_refines (arrayAt opened ⟨8,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨0,by scalar_tac⟩)) (co _) cl0
  obtain ⟨hl1,_,cl1,el1⟩ := semB_lift (arrayAt expected ⟨1,by scalar_tac⟩) (ce _)
  obtain ⟨d1,hd1,cd1,ed1⟩ := qm31_sub_refines (arrayAt opened ⟨9,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨1,by scalar_tac⟩)) (co _) cl1
  obtain ⟨hl2,_,cl2,el2⟩ := semB_lift (arrayAt expected ⟨2,by scalar_tac⟩) (ce _)
  obtain ⟨d2,hd2,cd2,ed2⟩ := qm31_sub_refines (arrayAt opened ⟨10,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨2,by scalar_tac⟩)) (co _) cl2
  obtain ⟨hl3,_,cl3,el3⟩ := semB_lift (arrayAt expected ⟨3,by scalar_tac⟩) (ce _)
  obtain ⟨d3,hd3,cd3,ed3⟩ := qm31_sub_refines (arrayAt opened ⟨11,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨3,by scalar_tac⟩)) (co _) cl3
  obtain ⟨hl4,_,cl4,el4⟩ := semB_lift (arrayAt expected ⟨4,by scalar_tac⟩) (ce _)
  obtain ⟨d4,hd4,cd4,ed4⟩ := qm31_sub_refines (arrayAt opened ⟨12,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨4,by scalar_tac⟩)) (co _) cl4
  obtain ⟨hl5,_,cl5,el5⟩ := semB_lift (arrayAt expected ⟨5,by scalar_tac⟩) (ce _)
  obtain ⟨d5,hd5,cd5,ed5⟩ := qm31_sub_refines (arrayAt opened ⟨13,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨5,by scalar_tac⟩)) (co _) cl5
  obtain ⟨hl6,_,cl6,el6⟩ := semB_lift (arrayAt expected ⟨6,by scalar_tac⟩) (ce _)
  obtain ⟨d6,hd6,cd6,ed6⟩ := qm31_sub_refines (arrayAt opened ⟨14,by scalar_tac⟩)
    (semBLift (arrayAt expected ⟨6,by scalar_tac⟩)) (co _) cl6
  have ct : CanonM31 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK := by
    unfold CanonM31 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
    decide
  obtain ⟨t,ht,ct,et⟩ := m31_add_refines (arrayAt expected ⟨7,by scalar_tac⟩)
    aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK (ce _) ct
  obtain ⟨hl7,_,cl7,el7⟩ := semB_lift t ct
  obtain ⟨d7,hd7,cd7,ed7⟩ := qm31_sub_refines (arrayAt opened ⟨15,by scalar_tac⟩)
    (semBLift t) (co _) cl7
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
  · simp only [semBRightSource,hp,bind_ok,lift,aspis_statement.poseidon2.RATE,
      array_index_at opened 8#usize (by scalar_tac),array_index_at opened 9#usize (by scalar_tac),array_index_at opened 10#usize (by scalar_tac),array_index_at opened 11#usize (by scalar_tac),array_index_at opened 12#usize (by scalar_tac),array_index_at opened 13#usize (by scalar_tac),array_index_at opened 14#usize (by scalar_tac),array_index_at opened 15#usize (by scalar_tac),
      array_index_at expected 0#usize (by scalar_tac),array_index_at expected 1#usize (by scalar_tac),array_index_at expected 2#usize (by scalar_tac),array_index_at expected 3#usize (by scalar_tac),array_index_at expected 4#usize (by scalar_tac),array_index_at expected 5#usize (by scalar_tac),array_index_at expected 6#usize (by scalar_tac),array_index_at expected 7#usize (by scalar_tac),
      show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,show (4#usize).val=4 from by scalar_tac,show (5#usize).val=5 from by scalar_tac,show (6#usize).val=6 from by scalar_tac,show (7#usize).val=7 from by scalar_tac,
      show (Usize.wrapping_add 8#usize 1#usize)=9#usize from by apply UScalar.val_eq_imp; rw [semB_add _ _ (by scalar_tac)]; scalar_tac,show (Usize.wrapping_add 8#usize 2#usize)=10#usize from by apply UScalar.val_eq_imp; rw [semB_add _ _ (by scalar_tac)]; scalar_tac,show (Usize.wrapping_add 8#usize 3#usize)=11#usize from by apply UScalar.val_eq_imp; rw [semB_add _ _ (by scalar_tac)]; scalar_tac,show (Usize.wrapping_add 8#usize 4#usize)=12#usize from by apply UScalar.val_eq_imp; rw [semB_add _ _ (by scalar_tac)]; scalar_tac,show (Usize.wrapping_add 8#usize 5#usize)=13#usize from by apply UScalar.val_eq_imp; rw [semB_add _ _ (by scalar_tac)]; scalar_tac,show (Usize.wrapping_add 8#usize 6#usize)=14#usize from by apply UScalar.val_eq_imp; rw [semB_add _ _ (by scalar_tac)]; scalar_tac,show (Usize.wrapping_add 8#usize 7#usize)=15#usize from by apply UScalar.val_eq_imp; rw [semB_add _ _ (by scalar_tac)]; scalar_tac,
      show (8#usize).val=8 from by scalar_tac,show (9#usize).val=9 from by scalar_tac,show (10#usize).val=10 from by scalar_tac,show (11#usize).val=11 from by scalar_tac,show (12#usize).val=12 from by scalar_tac,show (13#usize).val=13 from by scalar_tac,show (14#usize).val=14 from by scalar_tac,show (15#usize).val=15 from by scalar_tac,
      hl0,hd0,hl1,hd1,hl2,hd2,hl3,hd3,hl4,hd4,hl5,hd5,hl6,hd6,ht,hl7,hd7,hq0,hr0,hq1,hr1]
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
      ed0,el0,ed1,el1,ed2,el2,ed3,el3,ed4,el4,ed5,el5,ed6,el6,ed7,el7,R0P.poseidonPackingFormula,ite_true,ite_false]
    · rfl
    · have ee : (t.val : QM31Exact) =
          ((arrayAt expected ⟨7,by scalar_tac⟩).val : QM31Exact)+
          (aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val : QM31Exact) := by
        change semanticBase t = semanticBase (arrayAt expected ⟨7,by scalar_tac⟩) +
          semanticBase aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
        unfold semanticBase
        rw [et]
        rfl
      rw [ee]
      rfl


#check semB_right_digest
#print axioms semB_right_digest
end AspisRefine.Semantic
