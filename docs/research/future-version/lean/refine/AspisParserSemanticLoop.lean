import AspisParserSemanticInvariant

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

def semanticSrc (row : Nat) : Nat :=
  if row ≤ 2 then 32+5*row else if row ≤ 14 then 64+5*row
  else if row ≤ 25 then 155+453*(row-15) else if row = 26 then 6546 else 7015

def semanticDst (row : Nat) : Nat :=
  if row ≤ 2 then 32+5*row else if row ≤ 14 then 64+5*row
  else if row ≤ 25 then 171+901*(row-15) else if row = 26 then 12898 else 13831

/-- Finite shape arithmetic only: no proof bytes or recurrence payloads reduce. -/
theorem semantic_offsets_step (row : Nat) (hr : row < 27) :
    semanticSrc (row+1) = semanticSrc row+5+rowStored row ∧
    semanticDst (row+1) = semanticDst row+5+(rowShape row).2 ∧
    semanticSrc (row+1) ≤ 7015 ∧ semanticDst (row+1) ≤ 13831 ∧
    32 ≤ semanticDst row := by
  interval_cases row <;> decide

theorem range_u8_some (r : core.ops.range.Range U8) (h : r.start.val < r.end.val) :
    ∃ r', core.iter.range.IteratorRange.next core.iter.range.StepU8 r =
      .ok (some r.start,r') ∧ r'.start.val = r.start.val+1 ∧ r'.end = r.end := by
  obtain ⟨⟨o,r'⟩,hn,ho,hs,he⟩ := result_of_spec _ _
    (core.iter.range.IteratorRange.next_UScalar_some_spec (ty := UScalarTy.U8)
      (cloneInst := core.clone.CloneU8) (partialOrdInst := core.cmp.PartialOrdU8)
      (by intro x; rfl) (by intro a b; rfl) r h)
  subst o
  exact ⟨r',hn,hs,he⟩

theorem range_u8_none (r : core.ops.range.Range U8) (h : r.end.val ≤ r.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU8 r = .ok (none,r) := by
  obtain ⟨⟨o,r'⟩,hn,ho,he⟩ := result_of_spec _ _
    (core.iter.range.IteratorRange.next_UScalar_none_spec (ty := UScalarTy.U8)
      (cloneInst := core.clone.CloneU8) (partialOrdInst := core.cmp.PartialOrdU8)
      (by intro a b; rfl) r h)
  subst o
  subst r'
  exact hn

/-- All remaining outer rows run successfully at their derived offsets.
The prefix before the current row is preserved through the entire suffix. -/
theorem expand_semantic_loop_result (iter : core.ops.range.Range U8)
    (encoded out : Slice U8) (src dst : Usize)
    (hend : iter.end = 27#u8) (hr : iter.start.val ≤ 27)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831)
    (hs : src.val = semanticSrc iter.start.val)
    (hd : dst.val = semanticDst iter.start.val) :
    ∃ v, compact.expand_semantic_loop iter encoded out src dst = .ok (.Ok (),v) ∧
      v.val.length = 13831 ∧
      (modelBytes v).take 32 = (modelBytes out).take 32 := by
  by_cases hlt : iter.start.val < 27
  · obtain ⟨r',hn,hrs,hre⟩ := range_u8_some iter (by simpa [hend] using hlt)
    obtain ⟨hss,hds,hse,hde,h32⟩ := semantic_offsets_step iter.start.val hlt
    obtain ⟨out1,s,d,hstep,hsv,hdv,hl,hw,hprefix⟩ :=
      semanticStep_row_invariant encoded out iter.start r' src dst hlt he ho
        (by omega) (by omega)
    have hs' : s.val = semanticSrc r'.start.val := by rw [hrs,hss]; omega
    have hd' : d.val = semanticDst r'.start.val := by rw [hrs,hds]; omega
    obtain ⟨v,hv,hvl,hvp⟩ := expand_semantic_loop_result r' encoded out1 s d
      (hre.trans hend) (by omega) he (by omega) hs' hd'
    refine ⟨v,?_,hvl,?_⟩
    · unfold compact.expand_semantic_loop
      rw [loop.eq_1]
      dsimp only
      rw [expand_semantic_body_factor,hn]
      simpa [hstep,compact.expand_semantic_loop] using hv
    · rw [hvp]
      have hp := congrArg (List.take 32) hprefix
      simpa only [List.take_take,Nat.min_eq_left (show 32 ≤ dst.val by omega)] using hp
  · have hr27 : iter.start.val = 27 := by omega
    have hsrc : src.val = encoded.val.length := by simp [hs,hr27,semanticSrc,he]
    have hdst : dst.val = out.val.length := by simp [hd,hr27,semanticDst,ho]
    refine ⟨out,?_,ho,rfl⟩
    unfold compact.expand_semantic_loop
    rw [loop.eq_1]
    dsimp only
    rw [expand_semantic_body_factor,range_u8_none iter (by simp [hend,hr27])]
    simp [hsrc,hdst]
termination_by 27-iter.start.val
decreasing_by omega

/-- Total expansion on its exact length domain. This does not claim that
Prefix.parse accepts the resulting headers or field values. -/
theorem expand_semantic_result (encoded out : Slice U8)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831) :
    ∃ v, compact.expand_semantic encoded out = .ok (.Ok (),v) ∧
      v.val.length = 13831 ∧
      (modelBytes v).take 32 = (modelBytes encoded).take 32 := by
  obtain ⟨out1,hroot,hrootv⟩ := expand_semantic_root encoded out he ho
  have hl : out1.val.length = 13831 := by simp [hrootv,he,ho]
  obtain ⟨v,hv,hvl,hvp⟩ := expand_semantic_loop_result
    {start := 0#u8, «end» := compact.SEMANTIC_ROWS} encoded out1 32#usize 32#usize
    (by simp [compact.SEMANTIC_ROWS]) (by decide) he hl (by rfl) (by rfl)
  refine ⟨v,hroot.trans hv,hvl,?_⟩
  rw [hvp]
  simp [modelBytes,hrootv,he,List.map_append,List.map_take,List.map_drop,List.take_append]

/-- Exact success domain of the emitted expansion on every pair of slices. -/
theorem expand_semantic_success_iff (encoded out : Slice U8) :
    (∃ v, compact.expand_semantic encoded out = .ok (.Ok (),v)) ↔
      encoded.val.length = 7015 ∧ out.val.length = 13831 := by
  constructor
  · rintro ⟨v,hv⟩
    by_cases he : encoded.val.length = 7015
    · by_cases ho : out.val.length = 13831
      · exact ⟨he,ho⟩
      · rw [expand_semantic_length_reject encoded out (Or.inr ho)] at hv
        simp at hv
    · rw [expand_semantic_length_reject encoded out (Or.inl he)] at hv
      simp at hv
  · rintro ⟨he,ho⟩
    obtain ⟨v,hv,_,_⟩ := expand_semantic_result encoded out he ho
    exact ⟨v,hv⟩

#print axioms expand_semantic_success_iff

#print axioms semantic_offsets_step
#print axioms range_u8_some
#print axioms range_u8_none
#print axioms expand_semantic_loop_result
#print axioms expand_semantic_result
end
end AspisRefine.Parser
