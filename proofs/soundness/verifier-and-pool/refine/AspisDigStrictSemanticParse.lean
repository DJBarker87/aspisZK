import AspisDigStrictSemanticRecords

/-! Strict record coverage is a consequence of successful compact parsing,
including zero-padded low-wide values and both full circle records. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft

/-- Every selected row size is a whole number of wide slots. -/
theorem row_size_aligned (row : Nat) :
    (rowShape row).2 = 32*((rowShape row).2/32) := by
  unfold rowShape
  split_ifs <;> norm_num

theorem logicalPayload_length (row : Nat) (c : Bytes)
    (hl : c.length = if 14 ≤ row then (rowShape row).2/2 else (rowShape row).2) :
    (logicalPayload row c).length = (rowShape row).2 := by
  by_cases h14 : 14 ≤ row
  · have hs := row_size_aligned row
    rw [if_pos h14] at hl
    simp only [logicalPayload,if_pos h14]
    rw [Parser.model_expand_length c _ (by omega)]
    exact hs.symm
  · simpa only [logicalPayload,if_neg h14] using hl

theorem logicalFrame_header (row : Nat) (c : Bytes)
    (hl : c.length = if 14 ≤ row then (rowShape row).2/2 else (rowShape row).2) :
    logicalFrame row c =
      (⟨(rowShape row).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row).2) ++
        logicalPayload row c := by
  simp only [logicalFrame,RecordFrameCodec.frame,RecordFrameCodec.header,
    logicalPayload_length row c hl,← le32_public,List.singleton_append]

/-- Induction over the actual compact row parser, without evaluating any
concrete field sequence or generated recurrence. -/
theorem semanticRows_strict (fuel row : Nat) (b : Bytes) (rs : List Bytes)
    (hbound : row+fuel ≤ 27)
    (h : OraclePortCompactDraft.semanticRows fuel row b = some rs) :
    ∀ i, i < fuel → StrictRecord (row+i) (rs[i]?.getD []) := by
  induction fuel generalizing row b rs with
  | zero => intro i hi; omega
  | succ fuel ih =>
    have hr : row < 27 := by omega
    cases hs : rowShape row with
    | mk tag size =>
      by_cases h14 : 14 ≤ row
      all_goals
        simp only [OraclePortCompactDraft.semanticRows,hs,h14,ite_true,ite_false,
          true_and,false_and] at h
        split_ifs at h <;> try contradiction
        cases ht : OraclePortCompactDraft.semanticRows fuel (row+1)
            (b.drop (5 + (if 14 ≤ row then size/2 else size))) with
        | none =>
          simp only [h14,ite_true,ite_false] at ht
          simp [ht] at h
        | some tail =>
          simp only [h14,ite_true,ite_false] at ht
          simp [ht] at h
          try obtain ⟨hca,h⟩ := h
          try subst rs
          intro i hi
          cases i with
          | zero =>
            simp only [Nat.add_zero,List.getElem?_cons_zero,Option.getD_some]
            let c := slice b 5 (if 14 ≤ row then size/2 else size)
            have hc : c.length = if 14 ≤ row then (rowShape row).2/2 else (rowShape row).2 := by
              rw [hs]
              exact AspisOneTx.slice_length b 5 _ (by simp only [h14,ite_true,ite_false]; omega)
            have hcan : 14 ≤ row → canonical c := by
              intro hh
              first
              | simpa only [c,hs,h14,ite_true,ite_false] using (hca hh)
              | exact Classical.not_not.mp (by assumption)
              | omega
            have hstrict := strict_record_shape row hr c hc hcan
            have hh : b.take 5 = (⟨tag%256,Nat.mod_lt _ (by decide)⟩ :: le32 size) :=
              Classical.not_not.mp (by assumption)
            have hf : b.take 5 ++ logicalPayload row c = logicalFrame row c := by
              rw [logicalFrame_header row c hc,hs,hh]
            have he : StrictRecord row (b.take 5 ++ logicalPayload row c) := by
              rw [hf]
              exact hstrict
            simpa only [logicalPayload,hs,c,h14,ite_true,ite_false] using he
          | succ i =>
            simp only [List.getElem?_cons_succ]
            have he := ih (row+1) _ tail (by omega) ht i (by omega)
            simpa only [Nat.add_assoc,Nat.add_comm 1 i] using he

/-- Successful parseSummed supplies every strict semantic/circle record
needed before the opening rows; no decoded payload is supplied by a caller. -/
theorem parsed_strict_records (b : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed b = some parsed) :
    ∀ i, i < 27 → StrictRecord i (parsed.semantic[i]?.getD []) := by
  unfold AspisOneTx.parseSummed at hp
  split at hp
  · contradiction
  · split at hp
    · contradiction
    · cases hrs : OraclePortCompactDraft.semanticRows 27 0 (slice b 48 6983) with
      | none => simp [hrs] at hp
      | some rs =>
        simp [hrs] at hp
        subst parsed
        simpa only [Nat.zero_add] using semanticRows_strict 27 0 _ rs (by omega) hrs

#print axioms row_size_aligned
#print axioms logicalPayload_length
#print axioms logicalFrame_header
#print axioms semanticRows_strict
#print axioms parsed_strict_records
end AspisRefine.Messages
end
