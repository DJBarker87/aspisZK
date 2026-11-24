import AspisRRKS83Failure

/-! The observable uses the existing recorded extractor's pipeline. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS83
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1
attribute [local instance] Classical.propDecidable

theorem extractWords_recorded (run : RawCutProverCompiler.RunView)
    (coins : GSConcreteByteDecoderBank.RawCoins) :
    extractWords run.2.1.1 (RawCutWordsFromRunExecutableBin.wordsFromRun run) coins =
      RawRecordedPublicSpendExtractorBin.extract run coins := by
  rfl

theorem failureObservable_recorded (run : RawCutProverCompiler.RunView) :
    failureObservable run.2.1.1 (RawCutWordsFromRunExecutableBin.wordsFromRun run) run.2.2 =
      RawRecordedOracleExtractionMassBin.failureMass run := by
  rfl

#print axioms extractWords_recorded
#print axioms failureObservable_recorded
end AspisRR.RoundKS83
end
