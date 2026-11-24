import AspisRRKS80Law

/-! Joint transport of parameterized recovered words and the acceptance decision. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS81
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.BinMerkle32Path
open RawCutProverCompiler (Prover experiment)
open OracleDecisionFeasibilityCore (Decision)
open AspisRec40.Frames (V)

theorem words_accept_law (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover) (f : CanonicalCutEnrichedTranscript.Words → Bool → ℚ) :
    lazyMean (RawCutProverCompiler.experiment (AspisRec40.Decision.compiled D d
      (AspisRR.RoundKS79.wordsFromRun node D) P) (V D d)) emptyTable
      (fun run => f (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) =
    lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable
      (fun run => f (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [AspisRR.RoundKS79.words_compiled_eq_original]
  rw [AspisRec40.Decision.compiled_experiment_eval]

#print axioms words_accept_law
end AspisRR.RoundKS81
end
