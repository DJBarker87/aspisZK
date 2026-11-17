import AspisPinnedFinalProduct
import AspisPinnedFinalObservations
import AspisPinnedRecordedDerivedRow
import AspisPinnedOpeningChecks

/-! FinalPartR33 for the unchanged pinned recorded model-reader input.
RecordedAgreement is the sole experiment condition. ModelAccepts assembly
is out of scope. F1B remains MEASURED, not proved. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned
attribute [local irreducible] words proofBytes FinalRounds FinalClaimS FinalRhs2 FinalLambda

/-- Symbolic projection of an embedded challenge; no concrete field reduction. -/
theorem final_part_rho_embedding (r : QM31Exact) :
    SelectedChallengeMap.rhoOf (LiteralOpeningView.eK r) = r := by
  rfl

/-- The final predicate uses exactly the input returned by the first-33 reader
and the actual typed transcript, including its recorded suffix rows 33--39. -/
theorem pinned_input_final_part_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      AspisR33.FinalPartR33 (typedRows pinnedParsed pinnedQueries tr) i.data pinnedQueries
        (SelectedChallengeMap.rhoOf i.rho) := by
  dsimp only
  obtain ⟨i,hq,hi,hfinal⟩ := pinned_input_final_product_of_recorded D E H hrecord
  obtain ⟨j,_,hj,_,hclaim,_⟩ := pinned_input_opening_checks_of_recorded D E H hrecord
  have same : j = i := Option.some.inj (hj.symm.trans hi)
  subst j
  obtain ⟨k,_,hk,hrhs⟩ := pinned_input_rhs2_of_recorded D E H hrecord
  have same : k = i := Option.some.inj (hk.symm.trans hi)
  subst k
  refine ⟨i,hq,hi,AspisR33.claimsMessage FinalClaimS FinalRhs2,
    LiteralOpeningView.eK FinalLambda,reply0117,FinalClaimS,FinalRhs2,FinalRounds,
    FinalRoundsLength,pinned_combining_entry_of_recorded D E H hrecord,rfl,
    AspisR33.decodePairS_claimsMessage _ _,hclaim.symm,hrhs.symm,?_,?_⟩
  · intro b hb
    exact pinned_certificate_entries_of_recorded D E H hrecord ⟨b,hb⟩
  · rw [final_part_rho_embedding]
    exact hfinal

#check @final_part_rho_embedding
#print axioms final_part_rho_embedding
#check @pinned_input_final_part_of_recorded
#print axioms pinned_input_final_part_of_recorded
end AspisRefine.PinnedArithmetic
