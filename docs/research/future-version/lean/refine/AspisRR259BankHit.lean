import AspisRR258Bank

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round259
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open RawCutWordsFromRunExecutableBin LiteralFreshBankAbortComposition
open AspisR33 AspisR33.FailureBound
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract
  R0C.V3.hitsChain3 GenericNoHit.hitFrom LiteralClassifier.bad AspisAcceptance.bad
  AspisR33.exp AspisR33.transcriptR33

/-- With the terminal checks, extractor failure is bounded by the classifier-hit
indicator and the bank-abort allowance; this holds for any checked run. -/
theorem failure_le_hit_add_bank (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (run : RawCutProverCompiler.RunView)
    (checks : LiteralAcceptanceTerminal.Checks run.2.1.1
      ((LiteralByteProtocol.protocol D).transcript H run.2.1.1
        (RawCutTranscriptRun.proof (wordsFromRun run) run.2.1.2) 33).rounds) :
    failureMass run ≤ indicator (GenericNoHit.hitFrom LiteralClassifier.bad run.2.1.1 []
      ((LiteralByteProtocol.protocol D).transcript H run.2.1.1
        (RawCutTranscriptRun.proof (wordsFromRun run) run.2.1.2) 33).rounds) + 1/(2:ℚ)^126 := by
  by_cases hit : GenericNoHit.hitFrom LiteralClassifier.bad run.2.1.1 []
      ((LiteralByteProtocol.protocol D).transcript H run.2.1.1
        (RawCutTranscriptRun.proof (wordsFromRun run) run.2.1.2) 33).rounds
  · have bound : failureMass run ≤ 1 := by
      unfold failureMass
      apply le_trans (mean_mono ?_) (by rw [mean_const])
      intro coins
      unfold indicator
      split <;> norm_num
    have nonneg : (0 : ℚ) ≤ 1/(2:ℚ)^126 := by positivity
    simpa only [indicator, if_pos hit] using bound.trans (le_add_of_nonneg_right nonneg)
  · simpa only [indicator, if_neg hit, zero_add] using
      Round258.failure_le_bank_of_checks_noHit D H run checks hit

#print axioms failure_le_hit_add_bank
end AspisRR.Round259
end
