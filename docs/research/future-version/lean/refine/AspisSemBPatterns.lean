import AspisSemBPrepare8
import AspisSemBPatternModel
import AspisSemBLift
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- The complete optimized copy pattern kernel against the literal model.
Canonicality and the ordered-map library contract are the only assumptions. -/
theorem SemBFact_pattern_values_windowed (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (openings : Array aspis_core.field.QM31 16#usize) (lambda : aspis_core.field.QM31)
    (co : ∀ j, CanonQM31 (arrayAt openings j)) (cl : CanonQM31 lambda) :
    ∃ out, pattern_values_windowed openings lambda=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 14, absQM31 (arrayAt out j)=
        R0P.copyPatternValuesLiteral (fun k => absQM31 (arrayAt openings k)) (absQM31 lambda) j) := by
  obtain ⟨powers,hpowers,cpowers,epowers⟩ := SemBFact_pattern_powers lambda cl
  obtain ⟨prepared,hprepared,cprepared⟩ := semB_prepare8 contract powers cpowers
  let model := fun k : Fin 16 => absQM31 (arrayAt openings k)
  obtain ⟨window_0,hwindow_0,cwindow_0,ewindow_0⟩ := SemBFact_pattern_window prepared
    (fun j => arrayAt powers ⟨j.val,by have := j.isLt; scalar_tac⟩) openings 0#usize
    (by scalar_tac) cprepared co
  have w0 : absQM31 window_0=semBModelWindow model (absQM31 lambda) 0 := by
    rw [ewindow_0]
    unfold semBWindowSum semBModelWindow
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext j
    -- The summand is symbolic, with the native address proved in bounds.
    have hj : j.val<8 := j.isLt
    simp only [show (0#usize).val=0 from by scalar_tac,Nat.zero_add,Nat.add_zero,
      dif_pos (by omega : j.val<8 ∧ j.val<16),epowers,semB_copyPowers]
    simpa only [model,Fin.val_zero,Nat.zero_add]
  obtain ⟨window_1,hwindow_1,cwindow_1,ewindow_1⟩ := SemBFact_pattern_window prepared
    (fun j => arrayAt powers ⟨j.val,by have := j.isLt; scalar_tac⟩) openings 1#usize
    (by scalar_tac) cprepared co
  have w1 : absQM31 window_1=semBModelWindow model (absQM31 lambda) 1 := by
    rw [ewindow_1]
    unfold semBWindowSum semBModelWindow
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext j
    -- The summand is symbolic, with the native address proved in bounds.
    have hj : j.val<8 := j.isLt
    simp only [show (1#usize).val=1 from by scalar_tac,Nat.zero_add,Nat.add_zero,
      dif_pos (by omega : j.val<8 ∧ 1+j.val<16),epowers,semB_copyPowers]
    rfl
  obtain ⟨window_2,hwindow_2,cwindow_2,ewindow_2⟩ := SemBFact_pattern_window prepared
    (fun j => arrayAt powers ⟨j.val,by have := j.isLt; scalar_tac⟩) openings 2#usize
    (by scalar_tac) cprepared co
  have w2 : absQM31 window_2=semBModelWindow model (absQM31 lambda) 2 := by
    rw [ewindow_2]
    unfold semBWindowSum semBModelWindow
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext j
    -- The summand is symbolic, with the native address proved in bounds.
    have hj : j.val<8 := j.isLt
    simp only [show (2#usize).val=2 from by scalar_tac,Nat.zero_add,Nat.add_zero,
      dif_pos (by omega : j.val<8 ∧ 2+j.val<16),epowers,semB_copyPowers]
    rfl
  obtain ⟨window_8,hwindow_8,cwindow_8,ewindow_8⟩ := SemBFact_pattern_window prepared
    (fun j => arrayAt powers ⟨j.val,by have := j.isLt; scalar_tac⟩) openings 8#usize
    (by scalar_tac) cprepared co
  have w8 : absQM31 window_8=semBModelWindow model (absQM31 lambda) 8 := by
    rw [ewindow_8]
    unfold semBWindowSum semBModelWindow
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext j
    -- The summand is symbolic, with the native address proved in bounds.
    have hj : j.val<8 := j.isLt
    simp only [show (8#usize).val=8 from by scalar_tac,Nat.zero_add,Nat.add_zero,
      dif_pos (by omega : j.val<8 ∧ 8+j.val<16),epowers,semB_copyPowers]
    rfl
  let result := Array.repeat 14#usize aspis_core.field.QM31.ZERO
  have cresult (j : Fin (14#usize).val) : CanonQM31 (arrayAt result j) := by
    simpa only [result,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
  let pqm := arrayAt prepared ⟨7,by scalar_tac⟩
  obtain ⟨q,hq,cq,eq⟩ := prepared_mul_invariant_refines pqm (arrayAt powers ⟨7,by scalar_tac⟩) window_8 (cprepared _) cwindow_8
  obtain ⟨q1,hq1,cq1,eq1⟩ := qm31_add_refines window_0 q cwindow_0 cq
  obtain ⟨result1,hresult1,eresult1⟩ := state_array_update result 0#usize q1 (by scalar_tac)
  have cresult1 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result1 j) := by
    rw [eresult1]; split_ifs
    · exact cq1
    · exact cresult j

  obtain ⟨result2,hresult2,eresult2⟩ := state_array_update result1 1#usize window_0 (by scalar_tac)
  have cresult2 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result2 j) := by
    rw [eresult2]; split_ifs
    · exact cwindow_0
    · exact cresult1 j

  let pqm1 := arrayAt prepared ⟨6,by scalar_tac⟩
  let q2 := arrayAt openings ⟨8,by scalar_tac⟩
  obtain ⟨q3,hq3,cq3,eq3⟩ := prepared_mul_invariant_refines pqm1 (arrayAt powers ⟨6,by scalar_tac⟩) q2 (cprepared _) (co ⟨8,by scalar_tac⟩)
  obtain ⟨q4,hq4,cq4,eq4⟩ := qm31_sub_refines window_2 q3 cwindow_2 cq3
  let q5 := arrayAt openings ⟨9,by scalar_tac⟩
  obtain ⟨q6,hq6,cq6,eq6⟩ := prepared_mul_invariant_refines pqm (arrayAt powers ⟨7,by scalar_tac⟩) q5 (cprepared _) (co ⟨9,by scalar_tac⟩)
  obtain ⟨q7,hq7,cq7,eq7⟩ := qm31_sub_refines q4 q6 cq4 cq6
  obtain ⟨result3,hresult3,eresult3⟩ := state_array_update result2 2#usize q7 (by scalar_tac)
  have cresult3 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result3 j) := by
    rw [eresult3]; split_ifs
    · exact cq7
    · exact cresult2 j

  let q8 := arrayAt openings ⟨6,by scalar_tac⟩
  obtain ⟨q9,hq9,cq9,eq9⟩ := prepared_mul_invariant_refines pqm1 (arrayAt powers ⟨6,by scalar_tac⟩) q8 (cprepared _) (co ⟨6,by scalar_tac⟩)
  obtain ⟨q10,hq10,cq10,eq10⟩ := qm31_sub_refines window_0 q9 cwindow_0 cq9
  let q11 := arrayAt openings ⟨7,by scalar_tac⟩
  obtain ⟨q12,hq12,cq12,eq12⟩ := prepared_mul_invariant_refines pqm (arrayAt powers ⟨7,by scalar_tac⟩) q11 (cprepared _) (co ⟨7,by scalar_tac⟩)
  obtain ⟨q13,hq13,cq13,eq13⟩ := qm31_sub_refines q10 q12 cq10 cq12
  obtain ⟨result4,hresult4,eresult4⟩ := state_array_update result3 3#usize q13 (by scalar_tac)
  have cresult4 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result4 j) := by
    rw [eresult4]; split_ifs
    · exact cq13
    · exact cresult3 j

  let pqm2 := arrayAt prepared ⟨0,by scalar_tac⟩
  let q14 := arrayAt openings ⟨0,by scalar_tac⟩
  obtain ⟨q15,hq15,cq15,eq15⟩ := prepared_mul_invariant_refines pqm2 (arrayAt powers ⟨0,by scalar_tac⟩) q14 (cprepared _) (co ⟨0,by scalar_tac⟩)
  let pqm3 := arrayAt prepared ⟨1,by scalar_tac⟩
  let q16 := arrayAt openings ⟨1,by scalar_tac⟩
  obtain ⟨q17,hq17,cq17,eq17⟩ := prepared_mul_invariant_refines pqm3 (arrayAt powers ⟨1,by scalar_tac⟩) q16 (cprepared _) (co ⟨1,by scalar_tac⟩)
  obtain ⟨q18,hq18,cq18,eq18⟩ := qm31_add_refines q15 q17 cq15 cq17
  obtain ⟨result5,hresult5,eresult5⟩ := state_array_update result4 4#usize q18 (by scalar_tac)
  have cresult5 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result5 j) := by
    rw [eresult5]; split_ifs
    · exact cq18
    · exact cresult4 j

  obtain ⟨q19,hq19,cq19,eq19⟩ := prepared_mul_invariant_refines pqm2 (arrayAt powers ⟨0,by scalar_tac⟩) q8 (cprepared _) (co ⟨6,by scalar_tac⟩)
  obtain ⟨q20,hq20,cq20,eq20⟩ := prepared_mul_invariant_refines pqm3 (arrayAt powers ⟨1,by scalar_tac⟩) q11 (cprepared _) (co ⟨7,by scalar_tac⟩)
  obtain ⟨q21,hq21,cq21,eq21⟩ := qm31_add_refines q19 q20 cq19 cq20
  obtain ⟨result6,hresult6,eresult6⟩ := state_array_update result5 5#usize q21 (by scalar_tac)
  have cresult6 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result6 j) := by
    rw [eresult6]; split_ifs
    · exact cq21
    · exact cresult5 j

  obtain ⟨q22,hq22,cq22,eq22⟩ := prepared_mul_invariant_refines pqm2 (arrayAt powers ⟨0,by scalar_tac⟩) q14 (cprepared _) (co ⟨0,by scalar_tac⟩)
  obtain ⟨result7,hresult7,eresult7⟩ := state_array_update result6 6#usize q22 (by scalar_tac)
  have cresult7 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result7 j) := by
    rw [eresult7]; split_ifs
    · exact cq22
    · exact cresult6 j

  let q23 := arrayAt openings ⟨10,by scalar_tac⟩
  obtain ⟨q24,hq24,cq24,eq24⟩ := prepared_mul_invariant_refines pqm2 (arrayAt powers ⟨0,by scalar_tac⟩) q23 (cprepared _) (co ⟨10,by scalar_tac⟩)
  obtain ⟨result8,hresult8,eresult8⟩ := state_array_update result7 7#usize q24 (by scalar_tac)
  have cresult8 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result8 j) := by
    rw [eresult8]; split_ifs
    · exact cq24
    · exact cresult7 j

  obtain ⟨q25,hq25,cq25,eq25⟩ := prepared_mul_invariant_refines pqm2 (arrayAt powers ⟨0,by scalar_tac⟩) q16 (cprepared _) (co ⟨1,by scalar_tac⟩)
  obtain ⟨result9,hresult9,eresult9⟩ := state_array_update result8 8#usize q25 (by scalar_tac)
  have cresult9 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result9 j) := by
    rw [eresult9]; split_ifs
    · exact cq25
    · exact cresult8 j

  let q26 := arrayAt openings ⟨2,by scalar_tac⟩
  obtain ⟨q27,hq27,cq27,eq27⟩ := prepared_mul_invariant_refines pqm2 (arrayAt powers ⟨0,by scalar_tac⟩) q26 (cprepared _) (co ⟨2,by scalar_tac⟩)
  obtain ⟨result10,hresult10,eresult10⟩ := state_array_update result9 9#usize q27 (by scalar_tac)
  have cresult10 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result10 j) := by
    rw [eresult10]; split_ifs
    · exact cq27
    · exact cresult9 j

  let q28 := semBLift 1051521018#u32
  obtain ⟨_,hq28,cq28,eq28⟩ := semB_lift 1051521018#u32 (by change (1051521018:Nat)<2147483647; omega)
  obtain ⟨q29,hq29,cq29,eq29⟩ := prepared_mul_invariant_refines pqm (arrayAt powers ⟨7,by scalar_tac⟩) q28 (cprepared _) cq28
  obtain ⟨q30,hq30,cq30,eq30⟩ := qm31_add_refines window_8 q29 cwindow_8 cq29
  obtain ⟨result11,hresult11,eresult11⟩ := state_array_update result10 10#usize q30 (by scalar_tac)
  have cresult11 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result11 j) := by
    rw [eresult11]; split_ifs
    · exact cq30
    · exact cresult10 j

  obtain ⟨result12,hresult12,eresult12⟩ := state_array_update result11 11#usize window_2 (by scalar_tac)
  have cresult12 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result12 j) := by
    rw [eresult12]; split_ifs
    · exact cwindow_2
    · exact cresult11 j

  obtain ⟨result13,hresult13,eresult13⟩ := state_array_update result12 12#usize window_1 (by scalar_tac)
  have cresult13 (j : Fin (14#usize).val) : CanonQM31 (arrayAt result13 j) := by
    rw [eresult13]; split_ifs
    · exact cwindow_1
    · exact cresult12 j

  obtain ⟨out,hout,eout⟩ := state_array_update result13 13#usize window_8 (by scalar_tac)
  have cout (j : Fin (14#usize).val) : CanonQM31 (arrayAt out j) := by
    rw [eout]; split_ifs
    · exact cwindow_8
    · exact cresult13 j

  dsimp only [pqm,pqm1,pqm2,pqm3,q2,q5,q8,q11,q14,q16,q23,q26,q28,result] at hq hq1 hresult1 hresult2 hq3 hq4 hq6 hq7 hresult3 hq9 hq10 hq12 hq13 hresult4 hq15 hq17 hq18 hresult5 hq19 hq20 hq21 hresult6 hq22 hresult7 hq24 hresult8 hq25 hresult9 hq27 hresult10 hq28 hq29 hq30 hresult11 hresult12 hresult13 hout
  have dup : q22=q15 := by
    have hh := hq22.symm.trans hq15
    exact Result.ok_injective hh
  subst q22
  refine ⟨out,?_,?_,?_⟩
  · simp only [pattern_values_windowed,hpowers,hprepared,bind_ok,hwindow_0,hwindow_1,hwindow_2,hwindow_8,
      array_index_at prepared 0#usize (by scalar_tac),array_index_at prepared 1#usize (by scalar_tac),array_index_at prepared 6#usize (by scalar_tac),array_index_at prepared 7#usize (by scalar_tac),
      array_index_at openings 0#usize (by scalar_tac),array_index_at openings 1#usize (by scalar_tac),array_index_at openings 2#usize (by scalar_tac),array_index_at openings 6#usize (by scalar_tac),array_index_at openings 7#usize (by scalar_tac),array_index_at openings 8#usize (by scalar_tac),array_index_at openings 9#usize (by scalar_tac),array_index_at openings 10#usize (by scalar_tac),
      show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,show (4#usize).val=4 from by scalar_tac,show (5#usize).val=5 from by scalar_tac,show (6#usize).val=6 from by scalar_tac,show (7#usize).val=7 from by scalar_tac,show (8#usize).val=8 from by scalar_tac,show (9#usize).val=9 from by scalar_tac,show (10#usize).val=10 from by scalar_tac,show (11#usize).val=11 from by scalar_tac,show (12#usize).val=12 from by scalar_tac,show (13#usize).val=13 from by scalar_tac,
      hq,hq1,hresult1,hresult2,hq3,hq4,hq6,hq7,hresult3,hq9,hq10,hq12,hq13,hresult4,hq15,hq17,hq18,hresult5,hq19,hq20,hq21,hresult6,hq22,hresult7,hq24,hresult8,hq25,hresult9,hq27,hresult10,hq28,hq29,hq30,hresult11,hresult12,hresult13,hout]
  · exact cout
  · intro j
    rw [semB_pattern_model]
    fin_cases j <;>
      simp [eout,eresult13,eresult12,eresult11,eresult10,eresult9,eresult8,eresult7,eresult6,eresult5,eresult4,eresult3,eresult2,eresult1,show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,show (4#usize).val=4 from by scalar_tac,show (5#usize).val=5 from by scalar_tac,show (6#usize).val=6 from by scalar_tac,show (7#usize).val=7 from by scalar_tac,show (8#usize).val=8 from by scalar_tac,show (9#usize).val=9 from by scalar_tac,show (10#usize).val=10 from by scalar_tac,show (11#usize).val=11 from by scalar_tac,show (12#usize).val=12 from by scalar_tac,show (13#usize).val=13 from by scalar_tac,Fin.val_zero,Fin.val_succ,Fin.val_natCast,ite_true,ite_false]
    all_goals simp only [eq30,eq29,eq28,eq27,eq25,eq24,eq22,eq21,eq20,eq19,eq18,eq17,eq15,eq13,eq12,eq10,eq9,eq7,eq6,eq4,eq3,eq1,eq,epowers,semB_copyPowers,pow_one,w0,w1,w2,w8,
      show (1051521018#u32).val=1051521018 from by scalar_tac]
    all_goals simp [eq28,show (16#usize).val=16 from by scalar_tac,show (1051521018#u32).val=1051521018 from by scalar_tac,arrayAt,model,pqm,pqm1,pqm2,pqm3,q2,q5,q8,q11,q14,q16,q23,q26,q28,result]

#print axioms SemBFact_pattern_values_windowed
end AspisRefine.Semantic
