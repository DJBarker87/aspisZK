import AspisPinnedOpeningChecks

/-! The source input, scalar checks and computed row-33 message share one
reader witness. The derived rhs2 remains the unchanged model expression. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned

theorem pinned_checked_derived_row_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let P := pinnedTranscript D E H 40
    let tr := LiteralTranscript.erasePrefix P
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      LiteralMatchingData.read (typedRows pinnedParsed pinnedQueries (AspisOneTx.take33 tr)) =
        some i.data ∧
      AspisOneTx.Boundaries i.data ∧
      i.data.p1.eval i.data.alpha1 = FinalClaimS ∧
      i.data.f = FinalMessageValues ∧
      AspisR33.read33 proofBytes (pinnedTranscript D E H 33) =
        some (FinalClaimS,
          AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
            (QueryResidualBridge.values i.data pinnedQueries)) ∧
      ∃ ch : LiteralTranscript.Challenge,
        P.rounds[33]? = some (AspisR33.claimsMessage FinalClaimS
          (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
            (QueryResidualBridge.values i.data pinnedQueries)),ch) := by
  dsimp only
  obtain ⟨i,hq,hi,hm,hr,ch,he⟩ := pinned_derived_row_of_recorded D E H hrecord
  obtain ⟨j,_,hj,hboundary,hclaim,hf⟩ := pinned_input_opening_checks_of_recorded D E H hrecord
  have same : i = j := Option.some.inj (hi.symm.trans hj)
  subst j
  rw [hclaim] at hr he
  exact ⟨i,hq,hi,hm,hboundary,hclaim,hf,hr,ch,he⟩

#print axioms pinned_checked_derived_row_of_recorded
end AspisRefine.PinnedArithmetic
