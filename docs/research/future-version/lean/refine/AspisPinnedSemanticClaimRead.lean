import AspisPinnedSemanticArithmetic
import AspisPinnedLowCodecCertificates

/-! The initial claim in the semantic arithmetic certificates is the stored
row-14 claim; no assigned or constructed-zero claim is substituted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned

def pinnedClaimLow : SemanticCoefficientCodec.LowWide := ⟨pinnedSemanticClaim,by rfl⟩
def pinnedClaimPayload : SemanticRecordCodec.RowPayload ⟨14,by omega⟩ :=
  ⟨.maskSum pinnedClaimLow,by rfl⟩

theorem pinned_claim_physical : sem14Physical = HonestCompactValues.compactLow pinnedClaimLow := by
  rw [compact_low_coordinates]
  change sem14Physical = ExactLeafFieldCodec.encodeQM31 pinnedSemanticClaim.re
  rw [pinnedSemanticClaim,word,encode_qm31_coordinates]
  rfl

theorem pinned_claim_logical : sem14Logical = SemanticRecordCodec.encode pinnedClaimPayload := by
  have h := HonestCompactValues.compactValues_expand (fun _ : Fin 1 => pinnedClaimLow)
  have hc : HonestCompactValues.compactValues (fun _ : Fin 1 => pinnedClaimLow) =
      HonestCompactValues.compactLow pinnedClaimLow := by
    simp only [HonestCompactValues.compactValues,FixedWidthDecoder.encode,List.ofFn_succ,List.ofFn_zero,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply]
  have he : FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow (fun _ : Fin 1 => pinnedClaimLow) =
      SemanticCoefficientCodec.encodeLow pinnedClaimLow := by
    simp only [FixedWidthDecoder.encode,List.ofFn_succ,List.ofFn_zero,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply]
  rw [hc,he] at h
  rw [sem14Logical,pinned_claim_physical,h]
  change HonestCompactRows.header 14 ++ SemanticCoefficientCodec.encodeLow pinnedClaimLow =
    RecordFrameCodec.frame 3 (SemanticCoefficientCodec.encodeLow pinnedClaimLow)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeLow_length]
  rfl

/-- Exact claim read from the unchanged stored semantic row. -/
theorem pinned_semantic_claim_read : SemanticRecordCodec.decode ⟨14,by omega⟩
    (rowBytes pinnedParsed 14) = some pinnedClaimPayload := by
  rw [rowBytes,ite_eq_left (by omega : (14:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨14,by omega⟩ sem14Logical = _
  rw [pinned_claim_logical]
  exact SemanticRecordCodec.decode_encode pinnedClaimPayload

#print axioms pinned_claim_physical
#print axioms pinned_claim_logical
#print axioms pinned_semantic_claim_read
end AspisRefine.PinnedArithmetic
