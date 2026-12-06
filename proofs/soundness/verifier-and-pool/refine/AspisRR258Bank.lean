import AspisRR224Union

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round258
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open RawCutWordsFromRunExecutableBin LiteralFreshBankAbortComposition
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts
open AspisR33 AspisR33.FailureBound AspisRefine.Collision
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract
  R0C.V3.hitsChain3 GenericNoHit.hitFrom LiteralClassifier.bad AspisAcceptance.bad
  AspisR33.exp AspisR33.transcriptR33

/-- Pointwise extractor reduction. On any run whose terminal checks hold and whose transcript has no classifier
hit, extractor failure is covered by the existing bank-abort allowance. -/
theorem failure_le_bank_of_checks_noHit (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (run : RawCutProverCompiler.RunView)
    (checks : LiteralAcceptanceTerminal.Checks run.2.1.1
      ((LiteralByteProtocol.protocol D).transcript H run.2.1.1
        (RawCutTranscriptRun.proof (wordsFromRun run) run.2.1.2) 33).rounds)
    (hno : ¬ GenericNoHit.hitFrom LiteralClassifier.bad run.2.1.1 []
      ((LiteralByteProtocol.protocol D).transcript H run.2.1.1
        (RawCutTranscriptRun.proof (wordsFromRun run) run.2.1.2) 33).rounds) :
    failureMass run ≤ 1/(2:ℚ)^126 := by
  apply le_trans (b := bankAbortMass
    (AspisWide.GSConcreteReceivedWordInputs.fromWords (initialWordsFromRun run)
      (fun _ => finalWordFromRun run)))
  · unfold failureMass
    apply mean_mono
    intro coins
    apply indicator_mono
    rintro ⟨_,hf⟩
    by_contra hn
    obtain ⟨w,hw,_⟩ := RawRecordedPublicSpendExtractorBin.extract_of_checks_noHit_bank
      D H run checks hno coins hn
    rw [hf] at hw
    cases hw
  · exact bankAbortMass_le _

#print axioms failure_le_bank_of_checks_noHit
end AspisRR.Round258
end
