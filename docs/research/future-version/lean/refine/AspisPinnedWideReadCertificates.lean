import AspisPinnedSourceRead
import AspisPinnedLowCodecCertificates

/-! Bounded wide-word reads and challenge preservation under restoration. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- Byte decoding is assembled from individual 32-byte cells. -/
theorem wide_sequence_read {n : Nat} (b : Bytes) (offset : Nat)
    (xs : Fin n → AspisWideTower.WideExact) (hlen : offset + n*32 ≤ b.length)
    (hc : ∀ j : Fin n, FoldedLeafCodec.decodeWide (slice b (offset+32*j.val) 32) =
      some (xs j)) : SelectedFieldSequenceCodec.decodeWide n (slice b offset (n*32)) = some xs := by
  apply (SelectedFieldSequenceCodec.decodeWide_eq_some_iff _ xs).mpr
  refine ⟨AspisOneTx.slice_length b offset (n*32) hlen,?_⟩
  intro j
  change FoldedLeafCodec.decodeWide (slice (slice b offset (n*32)) (32*j.val) 32) = _
  rw [AspisRefine.PinnedCertificates.slice_slice b offset (n*32) (32*j.val) 32 (by omega)]
  exact hc j

theorem typed_ordinary (p : Parsed) (q : Fin 22 → Fin 262144)
    (P : LiteralTranscript.Prefix) (j : Nat) :
    LiteralChallengeRead.ordinaryAt (typedRows p q (LiteralTranscript.erasePrefix P)) j =
      LiteralChallengeRead.ordinaryAt P.rounds j := by
  simp only [LiteralChallengeRead.ordinaryAt,typedRows,List.getElem?_mapIdx,
    LiteralTranscript.erasePrefix,List.getElem?_map]
  cases P.rounds[j]? with
  | none => rfl
  | some mc => rcases mc with ⟨m,c⟩; rfl

#print axioms wide_sequence_read
#print axioms typed_ordinary
end AspisRefine.PinnedArithmetic
