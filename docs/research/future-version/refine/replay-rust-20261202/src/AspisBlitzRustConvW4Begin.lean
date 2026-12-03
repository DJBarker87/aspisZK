import AspisBlitzRustConvW2Semantic
import AspisDigSemanticRecordState

set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisRefine
open AspisRefine.Semantic AspisRefine.SemanticTranscript
open AspisV8R19.SourceDuplexStep

private theorem array_mut_success (a : Array aspis_core.field.QM31 10#usize) (i : Usize) (hi : i.val < 10) :
    ∃ old back, Array.index_mut_usize a i = .ok (old,back) := by
  rw [Array.index_mut_usize,array_index_at a i hi]
  simp only [bind_tc_eq,bind_ok]
  exact ⟨_,_,rfl⟩

/-- Rows 0–14: native begin succeeds from record readers and initial order.
No semantic/transcript success call is a premise. -/
theorem semantic_begin_converse (H : Oracle) (p : r1_wire.Prefix) (t : T)
    (start : t.next_row = 0#u8)
    (readers : ∀ row : U8, row.val ≤ 14 → ∃ vr, r1_wire.Prefix.validated_record p row = .ok (.Ok vr)) :
    ∃ challenges out, r1_wire.begin (dig H) p t = .ok (.Ok challenges,out) := by
  obtain ⟨vr0,hr0⟩ := readers 0#u8 (by decide)
  have row0 : vr0.row = 0#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 0#u8 vr0 hr0)
  obtain ⟨q0,hq0,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t vr0
    (by rw [row0]; decide) (row0.trans start.symm)
  let t1 := next H t vr0.row vr0.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t vr0 = .ok (.Ok q0,t1) at hq0
  have order1 : t1.next_row = 1#u8 := by
    change U8.wrapping_add t.next_row 1#u8 = 1#u8
    rw [start]
    rfl
  obtain ⟨vr1,hr1⟩ := readers 1#u8 (by decide)
  have row1 : vr1.row = 1#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 1#u8 vr1 hr1)
  obtain ⟨q1,hq1,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t1 vr1
    (by rw [row1]; decide) (row1.trans order1.symm)
  let t2 := next H t1 vr1.row vr1.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t1 vr1 = .ok (.Ok q1,t2) at hq1
  have order2 : t2.next_row = 2#u8 := by
    change U8.wrapping_add t1.next_row 1#u8 = 2#u8
    rw [order1]
    rfl
  obtain ⟨vr2,hr2⟩ := readers 2#u8 (by decide)
  have row2 : vr2.row = 2#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 2#u8 vr2 hr2)
  obtain ⟨q2,hq2,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t2 vr2
    (by rw [row2]; decide) (row2.trans order2.symm)
  let t3 := next H t2 vr2.row vr2.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t2 vr2 = .ok (.Ok q2,t3) at hq2
  have order3 : t3.next_row = 3#u8 := by
    change U8.wrapping_add t2.next_row 1#u8 = 3#u8
    rw [order2]
    rfl
  obtain ⟨vr3,hr3⟩ := readers 3#u8 (by decide)
  have row3 : vr3.row = 3#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 3#u8 vr3 hr3)
  obtain ⟨q3,hq3,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t3 vr3
    (by rw [row3]; decide) (row3.trans order3.symm)
  let t4 := next H t3 vr3.row vr3.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t3 vr3 = .ok (.Ok q3,t4) at hq3
  have order4 : t4.next_row = 4#u8 := by
    change U8.wrapping_add t3.next_row 1#u8 = 4#u8
    rw [order3]
    rfl
  obtain ⟨vr4,hr4⟩ := readers 4#u8 (by decide)
  have row4 : vr4.row = 4#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 4#u8 vr4 hr4)
  obtain ⟨q4,hq4,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t4 vr4
    (by rw [row4]; decide) (row4.trans order4.symm)
  let t5 := next H t4 vr4.row vr4.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t4 vr4 = .ok (.Ok q4,t5) at hq4
  have order5 : t5.next_row = 5#u8 := by
    change U8.wrapping_add t4.next_row 1#u8 = 5#u8
    rw [order4]
    rfl
  obtain ⟨vr5,hr5⟩ := readers 5#u8 (by decide)
  have row5 : vr5.row = 5#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 5#u8 vr5 hr5)
  obtain ⟨q5,hq5,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t5 vr5
    (by rw [row5]; decide) (row5.trans order5.symm)
  let t6 := next H t5 vr5.row vr5.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t5 vr5 = .ok (.Ok q5,t6) at hq5
  have order6 : t6.next_row = 6#u8 := by
    change U8.wrapping_add t5.next_row 1#u8 = 6#u8
    rw [order5]
    rfl
  obtain ⟨vr6,hr6⟩ := readers 6#u8 (by decide)
  have row6 : vr6.row = 6#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 6#u8 vr6 hr6)
  obtain ⟨q6,hq6,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t6 vr6
    (by rw [row6]; decide) (row6.trans order6.symm)
  let t7 := next H t6 vr6.row vr6.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t6 vr6 = .ok (.Ok q6,t7) at hq6
  have order7 : t7.next_row = 7#u8 := by
    change U8.wrapping_add t6.next_row 1#u8 = 7#u8
    rw [order6]
    rfl
  obtain ⟨vr7,hr7⟩ := readers 7#u8 (by decide)
  have row7 : vr7.row = 7#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 7#u8 vr7 hr7)
  obtain ⟨q7,hq7,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t7 vr7
    (by rw [row7]; decide) (row7.trans order7.symm)
  let t8 := next H t7 vr7.row vr7.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t7 vr7 = .ok (.Ok q7,t8) at hq7
  have order8 : t8.next_row = 8#u8 := by
    change U8.wrapping_add t7.next_row 1#u8 = 8#u8
    rw [order7]
    rfl
  obtain ⟨vr8,hr8⟩ := readers 8#u8 (by decide)
  have row8 : vr8.row = 8#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 8#u8 vr8 hr8)
  obtain ⟨q8,hq8,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t8 vr8
    (by rw [row8]; decide) (row8.trans order8.symm)
  let t9 := next H t8 vr8.row vr8.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t8 vr8 = .ok (.Ok q8,t9) at hq8
  have order9 : t9.next_row = 9#u8 := by
    change U8.wrapping_add t8.next_row 1#u8 = 9#u8
    rw [order8]
    rfl
  obtain ⟨vr9,hr9⟩ := readers 9#u8 (by decide)
  have row9 : vr9.row = 9#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 9#u8 vr9 hr9)
  obtain ⟨q9,hq9,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t9 vr9
    (by rw [row9]; decide) (row9.trans order9.symm)
  let t10 := next H t9 vr9.row vr9.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t9 vr9 = .ok (.Ok q9,t10) at hq9
  have order10 : t10.next_row = 10#u8 := by
    change U8.wrapping_add t9.next_row 1#u8 = 10#u8
    rw [order9]
    rfl
  obtain ⟨vr10,hr10⟩ := readers 10#u8 (by decide)
  have row10 : vr10.row = 10#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 10#u8 vr10 hr10)
  obtain ⟨q10,hq10,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t10 vr10
    (by rw [row10]; decide) (row10.trans order10.symm)
  let t11 := next H t10 vr10.row vr10.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t10 vr10 = .ok (.Ok q10,t11) at hq10
  have order11 : t11.next_row = 11#u8 := by
    change U8.wrapping_add t10.next_row 1#u8 = 11#u8
    rw [order10]
    rfl
  obtain ⟨vr11,hr11⟩ := readers 11#u8 (by decide)
  have row11 : vr11.row = 11#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 11#u8 vr11 hr11)
  obtain ⟨q11,hq11,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t11 vr11
    (by rw [row11]; decide) (row11.trans order11.symm)
  let t12 := next H t11 vr11.row vr11.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t11 vr11 = .ok (.Ok q11,t12) at hq11
  have order12 : t12.next_row = 12#u8 := by
    change U8.wrapping_add t11.next_row 1#u8 = 12#u8
    rw [order11]
    rfl
  obtain ⟨vr12,hr12⟩ := readers 12#u8 (by decide)
  have row12 : vr12.row = 12#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 12#u8 vr12 hr12)
  obtain ⟨q12,hq12,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t12 vr12
    (by rw [row12]; decide) (row12.trans order12.symm)
  let t13 := next H t12 vr12.row vr12.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t12 vr12 = .ok (.Ok q12,t13) at hq12
  have order13 : t13.next_row = 13#u8 := by
    change U8.wrapping_add t12.next_row 1#u8 = 13#u8
    rw [order12]
    rfl
  obtain ⟨vr13,hr13⟩ := readers 13#u8 (by decide)
  have row13 : vr13.row = 13#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 13#u8 vr13 hr13)
  obtain ⟨q13,hq13,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t13 vr13
    (by rw [row13]; decide) (row13.trans order13.symm)
  let t14 := next H t13 vr13.row vr13.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t13 vr13 = .ok (.Ok q13,t14) at hq13
  have order14 : t14.next_row = 14#u8 := by
    change U8.wrapping_add t13.next_row 1#u8 = 14#u8
    rw [order13]
    rfl
  obtain ⟨vr14,hr14⟩ := readers 14#u8 (by decide)
  have row14 : vr14.row = 14#u8 := congrArg r1_wire.ValidatedRecord.row (validated_record_success p 14#u8 vr14 hr14)
  obtain ⟨q14,hq14,_,_⟩ := AspisBlitzRustConvW2.semantic_sample_converse H t14 vr14
    (by rw [row14]; decide) (row14.trans order14.symm)
  let t15 := next H t14 vr14.row vr14.framed
  change r1_wire.SemanticTranscript.semantic_validated (dig H) t14 vr14 = .ok (.Ok q14,t15) at hq14
  let a0 := Array.repeat 10#usize aspis_core.field.QM31.ZERO
  obtain ⟨old0,back0,hm0⟩ := array_mut_success a0 0#usize (by decide)
  let a1 := back0 q3
  obtain ⟨old1,back1,hm1⟩ := array_mut_success a1 1#usize (by decide)
  let a2 := back1 q4
  obtain ⟨old2,back2,hm2⟩ := array_mut_success a2 2#usize (by decide)
  let a3 := back2 q5
  obtain ⟨old3,back3,hm3⟩ := array_mut_success a3 3#usize (by decide)
  let a4 := back3 q6
  obtain ⟨old4,back4,hm4⟩ := array_mut_success a4 4#usize (by decide)
  let a5 := back4 q7
  obtain ⟨old5,back5,hm5⟩ := array_mut_success a5 5#usize (by decide)
  let a6 := back5 q8
  obtain ⟨old6,back6,hm6⟩ := array_mut_success a6 6#usize (by decide)
  let a7 := back6 q9
  obtain ⟨old7,back7,hm7⟩ := array_mut_success a7 7#usize (by decide)
  let a8 := back7 q10
  obtain ⟨old8,back8,hm8⟩ := array_mut_success a8 8#usize (by decide)
  let a9 := back8 q11
  obtain ⟨old9,back9,hm9⟩ := array_mut_success a9 9#usize (by decide)
  let a10 := back9 q12
  dsimp only [a0] at hm0
  dsimp only [a1] at hm1
  dsimp only [a2] at hm2
  dsimp only [a3] at hm3
  dsimp only [a4] at hm4
  dsimp only [a5] at hm5
  dsimp only [a6] at hm6
  dsimp only [a7] at hm7
  dsimp only [a8] at hm8
  dsimp only [a9] at hm9
  refine ⟨⟨q0,q1,q2,a10,q13,q14⟩,t15,?_⟩
  unfold r1_wire.begin
  simp! only [hr0,hq0,hr1,hq1,hr2,hq2,hr3,hq3,hr4,hq4,hr5,hq5,hr6,hq6,hr7,hq7,hr8,hq8,hr9,hq9,hr10,hq10,hr11,hq11,hr12,hq12,hr13,hq13,hr14,hq14,hm0,hm1,hm2,hm3,hm4,hm5,hm6,hm7,hm8,hm9,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,uncurry]

  rfl

#check semantic_begin_converse
#print axioms semantic_begin_converse
end AspisBlitzRustConvW4
end
