import AspisDigMsgsParser
namespace AspisRefine.Messages
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames
noncomputable section

private theorem expand_bound (n : Nat) (b : Bytes) : (expand n b).length ≤ 32*n := by
  induction n with
  | zero => simp [expand]
  | succ n ih =>
    have hs : (slice b (16*n) 16).length ≤ 16 := List.length_take_le _ _
    simp only [expand,List.range_succ,List.map_append,List.map_singleton,
      List.flatten_append,List.flatten_singleton,List.length_append,List.length_replicate]
    change (expand n b).length + ((slice b (16*n) 16).length+16) ≤ 32*(n+1)
    omega

private theorem semantic_bound (fuel row : Nat) (b : Bytes) (rs : List Bytes)
    (h : semanticRows fuel row b = some rs) : ∀ r ∈ rs, r.length ≤ 3717 := by
  induction fuel generalizing row b rs with
  | zero =>
    simp only [semanticRows] at h
    split at h <;> simp_all
  | succ fuel ih =>
    have hsize : (rowShape row).2 ≤ 3712 := by
      unfold rowShape
      split_ifs <;> simp
    by_cases hc : 14 ≤ row
    all_goals
      simp only [semanticRows,hc,ite_true,ite_false,true_and,false_and] at h
      split_ifs at h <;> try contradiction
      cases ht : semanticRows fuel (row+1)
          (b.drop (5 + (if 14 ≤ row then (rowShape row).2/2 else (rowShape row).2))) with
      | none =>
        first
        | have hh : 14 ≤ row := by omega
          simp only [if_pos hh] at ht
        | have hh : ¬14 ≤ row := by omega
          simp only [if_neg hh] at ht
        simp [ht] at h
      | some tail =>
        first
        | have hh : 14 ≤ row := by omega
          simp only [if_pos hh] at ht
        | have hh : ¬14 ≤ row := by omega
          simp only [if_neg hh] at ht
        simp [ht] at h
        try obtain ⟨_,h⟩ := h
        try subst rs
        intro r hr
        rcases List.mem_cons.mp hr with hr | hr
        · subst r
          have hh : (b.take 5).length ≤ 5 := List.length_take_le _ _
          have hx := expand_bound ((rowShape row).2/32) (slice b 5 ((rowShape row).2/2))
          have hy : (slice b 5 (rowShape row).2).length ≤ (rowShape row).2 := List.length_take_le _ _
          simp only [List.length_append]
          omega
        · exact ih (row+1) _ tail ht r hr

/-- The model parser's logical row sizes fit the existing message carrier.
No endpoint hypothesis is needed for the truncation in msgsOf. -/
theorem parsed_row_bounds (b : Bytes) (p : Parsed)
    (hp : AspisOneTx.parseSummed b = some p) : ParseFact_rowBounds b p := by
  have sem : ∀ r ∈ p.semantic, r.length ≤ 3717 := by
    unfold AspisOneTx.parseSummed at hp
    split at hp
    · contradiction
    · split at hp
      · contradiction
      · cases hrs : semanticRows 27 0 (slice b 48 6983) with
        | none => simp [hrs] at hp
        | some rs =>
          simp [hrs] at hp
          subst p
          exact semantic_bound 27 0 _ rs hrs
  intro i hlo hhi
  change (rowBytes (storedView b p) i).length ≤ 3717
  by_cases hi : i < 27
  · simp only [rowBytes,if_pos hi,storedView]
    cases he : p.semantic[i]? with
    | none => simp
    | some r =>
      simp only [Option.getD_some]
      exact sem r (List.mem_of_getElem? he)
  · have hs (off n : Nat) : (slice b off n).length ≤ n := List.length_take_le _ _
    have hx := expand_bound 29 (slice b 7031 464)
    simp only [rowBytes,if_neg hi,storedView]
    split_ifs <;> simp only [framed,List.length_append,le32,List.length_map,List.length_range]
    all_goals try simp only [List.length_nil]
    all_goals first | omega | have hh := hs 7495 32; omega | have hh := hs 7527 224; omega |
      have hh := hs 7751 256; omega | have hh := hs 8007 2048; omega

#print axioms parsed_row_bounds
end
end AspisRefine.Messages
