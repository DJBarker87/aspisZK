import AspisRR259BankHit
import AspisRR190Single

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round260
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4 RawRecordedOracleExtractionMassBin
open RawCutWordsFromRunExecutableBin AspisR33 AspisR33.FailureBound
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract
  R0C.V3.hitsChain3 GenericNoHit.hitFrom LiteralClassifier.bad AspisAcceptance.bad
  AspisR33.exp AspisR33.transcriptR33

/-- On an accepted recorded run off collision, an Aspis classifier hit or the
bank allowance covers extractor failure. -/
theorem accepted_failure_le_aspis_hit_add_bank (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (ha : (eval H (AspisR33.exp D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (AspisR33.exp D P))) :
    failureMass (eval H (AspisR33.exp D P)) ≤
      indicator (GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
        (eval H (AspisR33.exp D P)).2.1.1 []
        (AspisR33.FailureBound.rounds40 D P H (eval H (AspisR33.exp D P)))) + 1/(2:ℚ)^126 := by
  by_cases hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisR33.exp D P)).2.1.1 []
      (AspisR33.FailureBound.rounds40 D P H (eval H (AspisR33.exp D P)))
  · have bound : failureMass (eval H (AspisR33.exp D P)) ≤ 1 := by
      unfold failureMass
      apply le_trans (mean_mono ?_) (by rw [mean_const])
      intro coins
      unfold indicator
      split <;> norm_num
    simpa only [indicator, if_pos hit] using
      bound.trans (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(2:ℚ)^126))
  · obtain ⟨c⟩ := AspisR33.CleanJoin.accepted_checks40 D P Q hq H ha hc
    have align := AspisR33.CleanJoin.word_alignment40 D P Q hq H ha hc
    unfold AspisR33.FailureBound.rounds40 AspisR33.CleanFacts.rounds40 at hit c
    obtain ⟨checks, hno⟩ := AspisR33.FailureBound.clean_core D
      (AspisR33.CleanFacts.stored P H) H (eval H (AspisR33.exp D P)).2.1.1
      (eval H (AspisR33.exp D P)).2.1.2 _ align c hit
    simpa only [indicator, if_neg hit, zero_add] using
      Round258.failure_le_bank_of_checks_noHit D H (eval H (AspisR33.exp D P)) checks hno

#print axioms accepted_failure_le_aspis_hit_add_bank
end AspisRR.Round260
end
