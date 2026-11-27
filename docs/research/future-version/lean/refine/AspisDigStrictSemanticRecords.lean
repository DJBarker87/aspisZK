import AspisDigStrictSequences

/-! Strict semantic/circle record decoding from the compact row shapes.
The resulting predicate is proved here; it is never a caller assumption. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft

/-- Exactly the existing strict payload reader for each semantic/circle row. -/
def StrictRecord (row : Nat) (frame : Bytes) : Prop :=
  if h : row < 25 then
    ∃ p : SemanticRecordCodec.RowPayload ⟨row,h⟩,
      SemanticRecordCodec.decode ⟨row,h⟩ frame = some p
  else if row = 25 then
    ∃ p : CircleRecordCodec.Payload 0, CircleRecordCodec.decode 0 frame = some p
  else if row = 26 then
    ∃ p : CircleRecordCodec.Payload 1, CircleRecordCodec.decode 1 frame = some p
  else False

def logicalPayload (row : Nat) (compact : Bytes) : Bytes :=
  if 14 ≤ row then expand ((rowShape row).2/32) compact else compact

def logicalFrame (row : Nat) (compact : Bytes) : Bytes :=
  RecordFrameCodec.frame ⟨(rowShape row).1 % 256,Nat.mod_lt _ (by decide)⟩
    (logicalPayload row compact)

/-- All six row shapes are covered; compact field rows obtain actual strict
decoder values from their canonical limbs, rather than from a reader premise. -/
theorem strict_record_shape (row : Nat) (hr : row < 27) (c : Bytes)
    (hlen : c.length = if 14 ≤ row then (rowShape row).2/2 else (rowShape row).2)
    (hcanon : 14 ≤ row → canonical c) : StrictRecord row (logicalFrame row c) := by
  by_cases h2 : row = 2
  · subst row
    have hl : c.length = 32 := by simpa [rowShape] using hlen
    have hex : ∃ root, SemanticRecordCodec.decodeState c = some root := by
      unfold SemanticRecordCodec.decodeState
      rw [dif_pos hl]
      exact ⟨_,rfl⟩
    obtain ⟨root,hd⟩ := hex
    let p : SemanticRecordCodec.RowPayload 2 := ⟨.c2Root root,by simp [SemanticRecordCodec.validRow]⟩
    unfold StrictRecord
    rw [dif_pos (by omega : 2 < 25)]
    refine ⟨p,?_⟩
    have hf : logicalFrame 2 c = RecordFrameCodec.frame 1 c := by
      simp only [logicalFrame,logicalPayload,rowShape]
      rfl
    rw [hf]
    unfold SemanticRecordCodec.decode
    rw [dif_pos rfl,RecordFrameCodec.parse_frame 1 c 32 hl]
    simp only [Option.bind_some,hd,Option.map_some,p]
  · by_cases h14 : row = 14
    · subst row
      have hl : c.length = 16 := by simpa [rowShape] using hlen
      obtain ⟨x,hx⟩ := padded_low_decode c hl (hcanon (by omega))
      have ht : c.take 16 = c := List.take_of_length_le (by omega)
      have hexpand : expand 1 c = c ++ List.replicate 16 0 := by simp [expand,slice,ht]
      have he : SemanticCoefficientCodec.encodeLow x = expand 1 c := by
        rw [hexpand]
        exact SemanticCoefficientCodec.encodeLow_of_decode _ _ hx
      let p : SemanticRecordCodec.RowPayload 14 := ⟨.maskSum x,by simp [SemanticRecordCodec.validRow]⟩
      unfold StrictRecord
      rw [dif_pos (by omega : 14 < 25)]
      refine ⟨p,?_⟩
      have hf : logicalFrame 14 c = SemanticRecordCodec.encode p := by
        simp only [logicalFrame,logicalPayload,SemanticRecordCodec.encode,
          SemanticRecordCodec.payloadTag,SemanticRecordCodec.payloadBytes,p]
        rw [he]
        rfl
      rw [hf]
      exact SemanticRecordCodec.decode_encode p
    · by_cases hp : 15 ≤ row ∧ row ≤ 24
      · have hs : rowShape row = (2,896) := by simp [rowShape,h2,h14,hp]
        have hl : c.length = 16*28 := by simpa [hs,show 14 ≤ row by omega] using hlen
        obtain ⟨xs,hxs⟩ := expanded_low_sequence c 28 hl (hcanon (by omega))
        have he : SemanticCoefficientCodec.encodeCoefficients xs = expand 28 c :=
          SelectedFieldSequenceCodec.encodeLow_of_decode _ xs hxs
        let p : SemanticRecordCodec.RowPayload ⟨row,by omega⟩ :=
          ⟨.polynomial xs,by simp only [SemanticRecordCodec.validRow]; omega⟩
        unfold StrictRecord
        rw [dif_pos (by omega : row < 25)]
        refine ⟨p,?_⟩
        have hf : logicalFrame row c = SemanticRecordCodec.encode p := by
          simp only [logicalFrame,logicalPayload,hs,if_pos (by omega : 14 ≤ row),
            SemanticRecordCodec.encode,SemanticRecordCodec.payloadTag,SemanticRecordCodec.payloadBytes,p]
          rw [he]
          rfl
        rw [hf]
        exact SemanticRecordCodec.decode_encode p
      · by_cases h25 : row = 25
        · subst row
          have hl : c.length = 16*116 := by simpa [rowShape] using hlen
          obtain ⟨xs,hxs⟩ := expanded_low_sequence c 116 hl (hcanon (by omega))
          have he := SelectedFieldSequenceCodec.encodeLow_of_decode _ xs hxs
          have hf : logicalFrame 25 c = CircleRecordCodec.encode (row := 0) xs := by
            simp only [logicalFrame,logicalPayload,CircleRecordCodec.encode]
            rw [he]
            rfl
          unfold StrictRecord
          rw [dif_neg (by omega : ¬25 < 25),if_pos rfl]
          refine ⟨xs,?_⟩
          rw [hf]
          exact CircleRecordCodec.decode_encode (row := 0) xs
        · by_cases h26 : row = 26
          · subst row
            have hl : c.length = 16*29 := by simpa [rowShape] using hlen
            obtain ⟨xs,hxs⟩ := expanded_low_sequence c 29 hl (hcanon (by omega))
            have he := SelectedFieldSequenceCodec.encodeLow_of_decode _ xs hxs
            have hf : logicalFrame 26 c = CircleRecordCodec.encode (row := 1) xs := by
              simp only [logicalFrame,logicalPayload,CircleRecordCodec.encode]
              rw [he]
              rfl
            unfold StrictRecord
            rw [dif_neg (by omega : ¬26 < 25),if_neg (by omega : (26 : Nat) ≠ 25),if_pos rfl]
            refine ⟨xs,?_⟩
            rw [hf]
            exact CircleRecordCodec.decode_encode (row := 1) xs
          · have hsmall : row < 14 := by omega
            have hs : rowShape row = (0,0) := by simp [rowShape,h2,h14,hp,h25,h26]
            have hl : c.length = 0 := by simpa [hs,show ¬14 ≤ row by omega] using hlen
            have hc : c = [] := List.length_eq_zero_iff.mp hl
            let p : SemanticRecordCodec.RowPayload ⟨row,by omega⟩ :=
              ⟨.empty,by simp only [SemanticRecordCodec.validRow]; omega⟩
            unfold StrictRecord
            rw [dif_pos (by omega : row < 25)]
            refine ⟨p,?_⟩
            have hf : logicalFrame row c = SemanticRecordCodec.encode p := by
              simp only [logicalFrame,logicalPayload,hs,if_neg (by omega : ¬14 ≤ row),hc,
                SemanticRecordCodec.encode,SemanticRecordCodec.payloadTag,SemanticRecordCodec.payloadBytes,p]
              rfl
            rw [hf]
            exact SemanticRecordCodec.decode_encode p

#print axioms strict_record_shape
end AspisRefine.Messages
end
