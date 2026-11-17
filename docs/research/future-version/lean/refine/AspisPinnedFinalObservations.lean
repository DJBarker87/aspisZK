import AspisPinnedFinalSampler39
import AspisPinnedFinalClaim
import AspisHonestDecisionAssembly

/-! The final sampler and six certificate messages on the actual typed rows.
These observations do not assume a terminal arithmetic check. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower OraclePortCompactDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned

abbrev pinnedFinalRows (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) := typedRows pinnedParsed pinnedQueries
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40))

theorem pinned_combining_entry_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (pinnedFinalRows D E H)[33]? = some (AspisR33.claimsMessage FinalClaimS FinalRhs2,
      (.ordinary (LiteralOpeningView.eK FinalLambda),reply0117)) :=
  AspisRefine.HonestDecisionAssembly.typed_claims_entry _ _ _ _ _ _
    (finalEntry33_of_recorded D E H h)

theorem pinned_certificate_entries_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H)
    (j : Fin 6) :
    ∃ mb vb sb, (pinnedFinalRows D E H)[34+j.val]? = some (mb,(.ordinary vb,sb)) ∧
      AspisOneTx.decodePairS mb = some
        ((FinalRounds[j.val]'(by rw [FinalRoundsLength]; exact j.isLt)).2.1,
         (FinalRounds[j.val]'(by rw [FinalRoundsLength]; exact j.isLt)).2.2) ∧
      (FinalRounds[j.val]'(by rw [FinalRoundsLength]; exact j.isLt)).1 =
        SelectedChallengeMap.rhoOf vb := by
  fin_cases j
  · refine ⟨AspisR33.claimsMessage Final00Constant Final00Quadratic,
      LiteralOpeningView.eK Final00Point,reply0120,?_,?_,?_⟩
    · exact AspisRefine.HonestDecisionAssembly.typed_payload_entry _ _ _ 34 _ _
        (by omega) (by omega) (finalEntry34_of_recorded D E H h)
    · exact AspisR33.decodePairS_claimsMessage _ _
    · rfl
  · refine ⟨AspisR33.claimsMessage Final01Constant Final01Quadratic,
      LiteralOpeningView.eK Final01Point,reply0123,?_,?_,?_⟩
    · exact AspisRefine.HonestDecisionAssembly.typed_payload_entry _ _ _ 35 _ _
        (by omega) (by omega) (finalEntry35_of_recorded D E H h)
    · exact AspisR33.decodePairS_claimsMessage _ _
    · rfl
  · refine ⟨AspisR33.claimsMessage Final02Constant Final02Quadratic,
      LiteralOpeningView.eK Final02Point,reply0126,?_,?_,?_⟩
    · exact AspisRefine.HonestDecisionAssembly.typed_payload_entry _ _ _ 36 _ _
        (by omega) (by omega) (finalEntry36_of_recorded D E H h)
    · exact AspisR33.decodePairS_claimsMessage _ _
    · rfl
  · refine ⟨AspisR33.claimsMessage Final03Constant Final03Quadratic,
      LiteralOpeningView.eK Final03Point,reply0129,?_,?_,?_⟩
    · exact AspisRefine.HonestDecisionAssembly.typed_payload_entry _ _ _ 37 _ _
        (by omega) (by omega) (finalEntry37_of_recorded D E H h)
    · exact AspisR33.decodePairS_claimsMessage _ _
    · rfl
  · refine ⟨AspisR33.claimsMessage Final04Constant Final04Quadratic,
      LiteralOpeningView.eK Final04Point,reply0132,?_,?_,?_⟩
    · exact AspisRefine.HonestDecisionAssembly.typed_payload_entry _ _ _ 38 _ _
        (by omega) (by omega) (finalEntry38_of_recorded D E H h)
    · exact AspisR33.decodePairS_claimsMessage _ _
    · rfl
  · refine ⟨AspisR33.claimsMessage Final05Constant Final05Quadratic,
      LiteralOpeningView.eK Final05Point,reply0135,?_,?_,?_⟩
    · exact AspisRefine.HonestDecisionAssembly.typed_payload_entry _ _ _ 39 _ _
        (by omega) (by omega) (finalEntry39_of_recorded D E H h)
    · exact AspisR33.decodePairS_claimsMessage _ _
    · rfl

#print axioms pinned_combining_entry_of_recorded
#print axioms pinned_certificate_entries_of_recorded
end AspisRefine.PinnedArithmetic
