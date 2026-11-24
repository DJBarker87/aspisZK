import AspisRRKS83Failure

/-! Separate failure and log-event masses across compiler replay. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS84
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.BinMerkle32Path
open RawCutProverCompiler (Prover)
open OracleDecisionFeasibilityCore (Decision)
open AspisRec40.Frames (V)
attribute [local instance] Classical.propDecidable

def unionMass (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (event : RawCutProverCompiler.RunView → Prop) (run : RawCutProverCompiler.RunView) : ℚ :=
  mean (fun coins : GSConcreteByteDecoderBank.RawCoins => indicator
    ((run.2.2 = true ∧ AspisRR.RoundKS83.extractWords run.2.1.1
      (AspisRR.RoundKS79.wordsFromRun node D run) coins = none) ∨ event run))

theorem union_le_separate (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover) (event : RawCutProverCompiler.RunView → Prop) :
    lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable (unionMass node D event) ≤
      lazyMean (RawCutProverCompiler.experiment (AspisRec40.Decision.compiled D d
        (AspisRR.RoundKS79.wordsFromRun node D) P) (V D d)) emptyTable
        (fun run => AspisRR.RoundKS83.failureObservable run.2.1.1
          (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) +
      lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable
        (fun run => indicator (event run)) := by
  rw [AspisRR.RoundKS83.failure_law]
  calc
    _ ≤ lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable
        (fun run => AspisRR.RoundKS83.failureObservable run.2.1.1
          (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2 + indicator (event run)) := by
      apply AllAddressFiatShamir.lazyMean_mono_of_eval
      intro H
      unfold unionMass AspisRR.RoundKS83.failureObservable
      calc
        _ ≤ mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
            indicator ((eval H (RawCutProverCompiler.experiment P (V D d))).2.2 = true ∧
              AspisRR.RoundKS83.extractWords (eval H (RawCutProverCompiler.experiment P (V D d))).2.1.1
                (AspisRR.RoundKS79.wordsFromRun node D (eval H (RawCutProverCompiler.experiment P (V D d)))) coins = none) +
            indicator (event (eval H (RawCutProverCompiler.experiment P (V D d))))) :=
          mean_mono (fun _ => indicator_or_le _ _)
        _ = _ := by rw [mean_add, mean_const]
    _ = _ := lazyMean_add _ _ _ _

#print axioms union_le_separate
end AspisRR.RoundKS84
end
