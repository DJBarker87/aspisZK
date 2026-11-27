import AspisSecondContextWord
import AspisSecondFoldRead
import AspisSecondFoldRecord
import AspisCodecParserFacts
import AspisParserHeader

set_option autoImplicit false
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4

/-- The four strict decoders are total on the parser's canonical leaf domain. -/
theorem folded_decode_native (leaf : Slice U8) (hl : leaf.val.length = 128)
    (hc : canonical (codecModelBytes leaf)) :
    ∃ f, FoldedLeafCodec.decodeFolded (codecModelBytes leaf) = some f := by
  have fields : ∀ k : Fin 4, ∃ z, FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell leaf k.val)) = some z := by
    intro k
    have hlen : (finalMessageCell leaf k.val).val.length = 32 := by
      simp [finalMessageCell,List.slice_length,hl]
      omega
    apply (Parser.codec_wide_canonical _ hlen).mpr
    have hchunks := (Parser.canonical_chunks (codecModelBytes leaf) 8 4 (by decide)
      (by simp [codecModelBytes,hl])).mp hc k.val k.isLt
    change canonical (codecModelBytes (finalMessageCell leaf k.val))
    simpa only [codecModelBytes,finalMessageCell,Slice.from_val,List.slice,slice,
      List.map_drop,List.map_take,Nat.add_sub_cancel_left] using hchunks
  choose f hf using fields
  refine ⟨f,(FoldedLeafCodec.decodeFolded_eq_some_iff _ f).mpr ⟨?_,?_⟩⟩
  · simp [codecModelBytes,hl]
  · intro k
    simpa [codecModelBytes,finalMessageCell,List.slice,List.map_drop,List.map_take] using hf k

/-- The guarded source opening slice is the whole 22-record interval. -/
theorem fold_context_openings (proof : Slice U8) (p : verifier.Prepared)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (h : Join.FoldContext proof p geometry openings) :
    openings = Parser.byteSlice proof 10055 (22*832) := by
  obtain ⟨_,a,b,ha,hb,hs⟩ := h
  rw [Parser.offset_openings] at ha
  rw [Parser.packed_off_nodes] at hb
  have ea : a = 10055#usize := Result.ok_injective ha.symm
  have eb : b = 28359#usize := Result.ok_injective hb.symm
  subst a
  subst b
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at hs
  split at hs
  · have he := Result.ok_injective hs
    subst openings
    apply Slice.ext
    simp [Parser.byteSlice,Slice.slice,List.slice]
  · simp at hs

/-- Each native tree-2 payload is exactly the corresponding parsed occurrence. -/
theorem context_second_leaf_bytes
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : Join.FoldContext proof p geometry openings) (j : Fin 22) :
    codecModelBytes (finalSecondLeaf (finalSecondRecord openings j.val)) =
      slice (opening parsed j.val) 672 128 := by
  have hw := (AspisOneTx.parseSummed_header _ _ ctx.2.1).2
  rw [fold_context_openings proof p geometry openings fc]
  simp only [finalSecondLeaf,finalSecondRecord,Slice.from_val,codecModelBytes,List.slice,
    List.map_take,List.map_drop,Parser.byteSlice,Nat.add_mul,Nat.add_sub_cancel_left]
  change slice (slice (slice (codecModelBytes proof) 10055 (22*832)) (j.val*832) 832) 672 128 = _
  rw [Parser.slice_slice _ _ _ _ _ (by have := j.isLt; omega)]
  rw [← hw,Parser.slice_slice _ _ _ _ _ (by have := j.isLt; omega)]
  unfold opening
  rw [Parser.slice_slice _ _ _ _ _ (by omega)]
  rw [Nat.add_assoc]

/-- Payload consistency identifies every child of a reached parent with the
existing first-occurrence word. Only literal tree-2 bytes are required. -/
theorem context_second_cells
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : Join.FoldContext proof p geometry openings)
    (consistent : secondPayloadConsistent parsed q) :
    ∀ j : Fin 22, ∀ k : Fin 4, FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf (finalSecondRecord openings j.val)) k.val)) =
      some (i.data.V (childIndex (parentIndex (n := 65536) (q j)) k)) := by
  intro j k
  let leaf := finalSecondLeaf (finalSecondRecord openings j.val)
  have eb := context_second_leaf_bytes D X pub proof H mpub parsed p g q i ctx geometry openings fc j
  have hlmodel := (AspisOneTx.opening_fields_summed _ _ ctx.2.1 j.val j.isLt).2.2.2.2.1
  have hl : leaf.val.length = 128 := by
    have he := congrArg List.length eb
    simpa only [codecModelBytes,List.length_map,hlmodel] using he
  have hc : canonical (codecModelBytes leaf) := by
    rw [eb]
    have hs := (Parser.parseSummed_some_iff _ _).mp ctx.2.1
    have h := (hs.2.1.2.2.2 j.val (List.mem_range.mpr j.isLt)).2
    simpa only [opening,hs.2.2.2] using h
  obtain ⟨f,hf⟩ := folded_decode_native leaf hl hc
  have ev := context_second_word D X pub proof H mpub parsed p g q i ctx
  have ep := second_packed_at_query parsed q consistent j
  have childParent : MerkleIndexGeometry.foldedIndex (childIndex (parentIndex (n := 65536) (q j)) k) =
      parentIndex (n := 65536) (q j) := by
    apply Fin.ext
    simp only [MerkleIndexGeometry.foldedIndex,childIndex_val]
    have := k.isLt
    omega
  have childSlot : FoldedRecoveredWord.foldedSlot (childIndex (parentIndex (n := 65536) (q j)) k) = k := by
    apply Fin.ext
    simp only [FoldedRecoveredWord.foldedSlot,childIndex_val]
    have := k.isLt
    omega
  have ef : i.data.V (childIndex (parentIndex (n := 65536) (q j)) k) = f k := by
    rw [ev]
    simp only [words,CanonicalCutEnrichedTranscript.wordsFromMaps,childParent]
    change FoldedRecoveredWord.wordOfPacked (packed parsed q 2 ((q j).val/4)) _ = f k
    rw [FoldedRecoveredWord.wordOfPacked_success _ _ f _ ep (by rw [← eb]; exact hf),childSlot]
  rw [ef]
  have hd := FoldedLeafCodec.decodeFolded_slot (codecModelBytes leaf) f hf k
  simpa only [leaf,codecModelBytes,finalMessageCell,Slice.from_val,List.slice,
    List.map_take,List.map_drop,Nat.add_sub_cancel_left] using hd

#print axioms folded_decode_native
#print axioms fold_context_openings
#print axioms context_second_leaf_bytes
#print axioms context_second_cells
end AspisRefine.FinalRows
end
