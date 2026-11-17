import AspisPinnedSecondAggregation
import AspisPinnedCheckedDerivedRow

/-! The actual computed row-33 operand equals the recorded operand, under
finite oracle agreement only. This does not assert terminal acceptance. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned
attribute [local irreducible] words proofBytes PinnedOpeningPayloads

/-- The aggregation uses precisely the source input returned by the reader. -/
theorem pinned_input_rhs2_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
        (QueryResidualBridge.values i.data pinnedQueries) = FinalRhs2 := by
  dsimp only
  obtain ⟨i,hq,hi,hm,_,hρ⟩ := pinned_source_input_of_recorded D E H hrecord
  obtain ⟨view,hv,hd⟩ := pinned_matching_read_of_recorded D E H hrecord
  have he : typedRows pinnedParsed pinnedQueries (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40))) = pinnedReadRows D E H := by
    rw [pinned_transcript_messages]
    exact Messages.typedRows_take33 _ _ _
  rw [he,hd] at hm
  have same := (Option.some.inj hm).symm
  refine ⟨i,hq,hi,?_⟩
  rw [same,hρ,pinned_rho_tail_of_recorded D E H hrecord]
  exact selected_second_rhs2 view

/-- The computed row and actual reached message have both recorded operands. -/
theorem pinned_recorded_derived_row_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    AspisR33.read33 proofBytes (pinnedTranscript D E H 33) = some (FinalClaimS,FinalRhs2) ∧
    ∃ ch : LiteralTranscript.Challenge,
      (pinnedTranscript D E H 40).rounds[33]? =
        some (AspisR33.claimsMessage FinalClaimS FinalRhs2,ch) := by
  obtain ⟨i,hq,hi,hrhs⟩ := pinned_input_rhs2_of_recorded D E H hrecord
  obtain ⟨j,_,hj,_,_,_,_,hread,ch,hmsg⟩ :=
    pinned_checked_derived_row_of_recorded D E H hrecord
  have same : j = i := Option.some.inj (hj.symm.trans hi)
  subst j
  rw [hrhs] at hread hmsg
  exact ⟨hread,ch,hmsg⟩

#print axioms pinned_input_rhs2_of_recorded
#print axioms pinned_recorded_derived_row_of_recorded
end AspisRefine.PinnedArithmetic
