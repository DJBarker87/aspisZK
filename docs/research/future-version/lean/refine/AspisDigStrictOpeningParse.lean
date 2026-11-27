import AspisDigStrictSequences
import R1OpeningRecordCodec

/-! Strict opening-row decoding from the actual compact parser's scan checks.
No matching-data reader or arithmetic equation is a hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft

/-- Canonical limb bounds restrict to any contained word-aligned window. -/
theorem canonical_subslice (b : Bytes) (start count : Nat)
    (hb : 4*start+4*count ≤ b.length) (hc : canonical b) :
    canonical (slice b (4*start) (4*count)) := by
  apply (Parser.canonical_slice_iff b (4*start) count hb).mpr
  intro j hj
  have hk : start+j < b.length/4 := by omega
  have he := hc.2 (start+j) (List.mem_range.mpr hk)
  simpa only [Nat.mul_add] using he

theorem parsed_scan (b : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed b = some parsed) : scan b := by
  unfold AspisOneTx.parseSummed at hp
  split at hp
  · contradiction
  · split at hp
    · contradiction
    · rename_i hs
      exact Classical.not_not.mp hs

theorem slice_adjacent (b : Bytes) (off n m : Nat) :
    slice b off n ++ slice b (off+n) m = slice b off (n+m) := by
  unfold slice
  rw [← List.drop_drop]
  have ht := List.take_append_drop n ((b.drop off).take (n+m))
  simpa only [List.take_take,Nat.min_eq_left (by omega : n ≤ n+m),
    List.drop_take,Nat.add_sub_cancel_left] using ht

theorem length_frame (b : Bytes) : framed b = LengthFrameCodec.frame b := by
  simp only [framed,LengthFrameCodec.frame,le32_public]

def openingIndex : OpeningRecordCodec.Row → Nat
  | .gamma => 27 | .kappa => 28 | .first => 29
  | .second => 30 | .final => 31 | .rho => 32

/-- Normalize just the six small opening-row selectors. -/
theorem opening_row_bytes (parsed : Parsed) (row : OpeningRecordCodec.Row) :
    rowBytes parsed (openingIndex row) = (match row with
      | .gamma => framed (expand 29 (slice parsed.wire 7031 464))
      | .kappa => framed (slice parsed.wire 7495 32)
      | .first => framed (slice parsed.wire 7527 224)
      | .second => framed (slice parsed.wire 7751 256)
      | .final => framed (slice parsed.wire 8007 2048)
      | .rho => framed []) := by
  cases row <;> norm_num only [openingIndex,rowBytes,ite_true,ite_false]

/-- All six existing strict opening codecs return data on parsed compact
proofs, with their exact stored bytes and original field order. -/
theorem parsed_opening_records (b : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed b = some parsed) :
    ∀ row, ∃ p : OpeningRecordCodec.Payload row,
      OpeningRecordCodec.decode row (rowBytes parsed (openingIndex row)) = some p := by
  have hw := (AspisOneTx.parseSummed_header b parsed hp).2
  have hl := AspisOneTx.parsedSummed_length b parsed hp
  rw [hw] at hl
  have hs := parsed_scan b parsed hp
  have len (off n : Nat) (h : off+n ≤ b.length) : (slice b off n).length = n :=
    AspisOneTx.slice_length b off n h
  have hi : canonical (slice b 7495 32) := by
    have hh := canonical_subslice (slice b 7495 256) 0 8
      (by rw [len 7495 256 (by omega)] <;> omega) hs.2.1
    rw [Parser.slice_slice b 7495 256 0 32 (by omega)] at hh
    exact hh
  have hr0 : canonical (slice b 7527 224) := by
    have hh := canonical_subslice (slice b 7495 256) 8 56
      (by rw [len 7495 256 (by omega)] <;> omega) hs.2.1
    rw [Parser.slice_slice b 7495 256 32 224 (by omega)] at hh
    exact hh
  have hr1 : canonical (slice b 7783 224) := by
    have hh := canonical_subslice (slice b 7783 2272) 0 56
      (by rw [len 7783 2272 (by omega)] <;> omega) hs.2.2.1
    rw [Parser.slice_slice b 7783 2272 0 224 (by omega)] at hh
    exact hh
  have hf : canonical (slice b 8007 2048) := by
    have hh := canonical_subslice (slice b 7783 2272) 56 512
      (by rw [len 7783 2272 (by omega)] <;> omega) hs.2.2.1
    rw [Parser.slice_slice b 7783 2272 224 2048 (by omega)] at hh
    exact hh
  intro row
  cases row with
  | gamma =>
    obtain ⟨xs,hxs⟩ := expanded_low_sequence (slice b 7031 464) 29
      (len 7031 464 (by omega)) hs.1
    have he := SelectedFieldSequenceCodec.encodeLow_of_decode _ xs hxs
    refine ⟨xs,?_⟩
    have hr : rowBytes parsed (openingIndex .gamma) = OpeningRecordCodec.encode (row := .gamma) xs := by
      simp only [opening_row_bytes,hw]
      rw [length_frame,← he]
      rfl
    rw [hr]
    exact OpeningRecordCodec.decode_encode (row := .gamma) xs
  | kappa =>
    obtain ⟨x,hx⟩ := canonical_wide_decode (slice b 7495 32) (len 7495 32 (by omega)) hi
    have he := FoldedLeafCodec.encodeWide_of_decode _ x hx
    refine ⟨x,?_⟩
    have hr : rowBytes parsed (openingIndex .kappa) = OpeningRecordCodec.encode (row := .kappa) x := by
      simp only [opening_row_bytes,hw]
      rw [length_frame,← he]
      rfl
    rw [hr]
    exact OpeningRecordCodec.decode_encode (row := .kappa) x
  | first =>
    obtain ⟨xs,hxs⟩ := canonical_wide_sequence (slice b 7527 224) 7 (len 7527 224 (by omega)) hr0
    have he := SelectedFieldSequenceCodec.encodeWide_of_decode _ xs hxs
    refine ⟨xs,?_⟩
    have hr : rowBytes parsed (openingIndex .first) = OpeningRecordCodec.encode (row := .first) xs := by
      simp only [opening_row_bytes,hw]
      rw [length_frame,← he]
      rfl
    rw [hr]
    exact OpeningRecordCodec.decode_encode (row := .first) xs
  | second =>
    obtain ⟨xs,hxs⟩ := canonical_wide_sequence (slice b 7783 224) 7 (len 7783 224 (by omega)) hr1
    have he := SelectedFieldSequenceCodec.encodeWide_of_decode _ xs hxs
    have hroot : ∃ root, SemanticRecordCodec.decodeState (slice b 7751 32) = some root := by
      unfold SemanticRecordCodec.decodeState
      rw [dif_pos (len 7751 32 (by omega))]
      exact ⟨_,rfl⟩
    obtain ⟨root,hd⟩ := hroot
    have hb := SemanticRecordCodec.encode_decodeState _ root hd
    refine ⟨(root,xs),?_⟩
    have hr : rowBytes parsed (openingIndex .second) = OpeningRecordCodec.encode (row := .second) (root,xs) := by
      simp only [opening_row_bytes,hw]
      rw [length_frame,← slice_adjacent b 7751 32 224]
      simp only [OpeningRecordCodec.encode,OpeningRecordCodec.encodePayload,OpeningRecordCodec.stateBytes,OpeningRecordCodec.Payload]
      rw [hb,he]
    rw [hr]
    exact OpeningRecordCodec.decode_encode (row := .second) (root,xs)
  | final =>
    obtain ⟨xs,hxs⟩ := canonical_wide_sequence (slice b 8007 2048) 64 (len 8007 2048 (by omega)) hf
    have he := SelectedFieldSequenceCodec.encodeWide_of_decode _ xs hxs
    refine ⟨xs,?_⟩
    have hr : rowBytes parsed (openingIndex .final) = OpeningRecordCodec.encode (row := .final) xs := by
      simp only [opening_row_bytes,hw]
      rw [length_frame,← he]
      rfl
    rw [hr]
    exact OpeningRecordCodec.decode_encode (row := .final) xs
  | rho =>
    refine ⟨(),?_⟩
    have hr : rowBytes parsed (openingIndex .rho) = OpeningRecordCodec.encode (row := .rho) () := by
      simp only [opening_row_bytes]
      rw [length_frame]
      rfl
    rw [hr]
    exact OpeningRecordCodec.decode_encode (row := .rho) ()

#print axioms canonical_subslice
#print axioms parsed_scan
#print axioms slice_adjacent
#print axioms length_frame
#print axioms opening_row_bytes
#print axioms parsed_opening_records
end AspisRefine.Messages
end
