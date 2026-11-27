import AspisDigStrictLowPayload
import R1SelectedFieldSequenceCodec

/-! Strict payload sequence existence from the compact parser's canonical
limb predicate. All sequence lengths remain symbolic. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft

/-- Every exact canonical 32-byte value has a strict wide decoder result. -/
theorem canonical_wide_decode (b : Bytes) (hl : b.length = 32) (hc : canonical b) :
    ∃ x, FoldedLeafCodec.decodeWide b = some x := by
  have hfit : b.length ≤ Usize.max := by rw [hl]; scalar_tac
  let c := sourceSlice b hfit
  have hcl : c.val.length = 32 := by simp only [c,sourceSlice,Slice.from_val,List.length_map,hl]
  have hcb : codecModelBytes c = b := sourceSlice_bytes b hfit
  obtain ⟨x,hx⟩ := (Parser.codec_wide_canonical c hcl).mpr (by
    change canonical (codecModelBytes c)
    rw [hcb]
    exact hc)
  exact ⟨x,by rw [hcb] at hx; exact hx⟩

/-- Exact ordered wide-field sequences, for any finite number of slots. -/
theorem canonical_wide_sequence (b : Bytes) (n : Nat)
    (hl : b.length = 32*n) (hc : canonical b) :
    ∃ xs : Fin n → FoldedLeafCodec.Wide,
      SelectedFieldSequenceCodec.decodeWide n b = some xs := by
  have hchunks := (Parser.canonical_chunks b 8 n (by omega) hl).mp hc
  have hdec (i : Fin n) : ∃ x,
      FoldedLeafCodec.decodeWide (slice b (32*i.val) 32) = some x := by
    apply canonical_wide_decode
    · exact AspisOneTx.slice_length b _ _ (by omega)
    · exact hchunks i.val i.isLt
  let xs := fun i => Classical.choose (hdec i)
  refine ⟨xs, (SelectedFieldSequenceCodec.decodeWide_eq_some_iff b xs).mpr ⟨?_,?_⟩⟩
  · omega
  · intro i
    exact Classical.choose_spec (hdec i)

/-- The compact parser's expansion is exactly a strict ordered low-field
encoding, including every zero upper coordinate. -/
theorem expanded_low_sequence (b : Bytes) (n : Nat)
    (hl : b.length = 16*n) (hc : canonical b) :
    ∃ xs : Fin n → SemanticCoefficientCodec.LowWide,
      SelectedFieldSequenceCodec.decodeLow n (expand n b) = some xs := by
  have hchunks := (Parser.canonical_chunks b 4 n (by omega) hl).mp hc
  have hdec (i : Fin n) : ∃ x,
      SemanticCoefficientCodec.decodeLow
        (slice b (16*i.val) 16 ++ List.replicate 16 0) = some x := by
    apply padded_low_decode
    · exact AspisOneTx.slice_length b _ _ (by omega)
    · exact hchunks i.val i.isLt
  let xs := fun i => Classical.choose (hdec i)
  have henc : SelectedFieldSequenceCodec.encodeLow xs = expand n b := by
    unfold SelectedFieldSequenceCodec.encodeLow FixedWidthDecoder.encode expand
    rw [List.flatMap_def,List.map_ofFn]
    apply congrArg List.flatten
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_map,List.length_range]
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range]
      exact SemanticCoefficientCodec.encodeLow_of_decode _ _ (Classical.choose_spec (hdec ⟨i,by simpa using hi⟩))
  refine ⟨xs,?_⟩
  rw [← henc]
  exact SelectedFieldSequenceCodec.decodeLow_encode xs

#print axioms canonical_wide_decode
#print axioms canonical_wide_sequence
#print axioms expanded_low_sequence
end AspisRefine.Messages
end
