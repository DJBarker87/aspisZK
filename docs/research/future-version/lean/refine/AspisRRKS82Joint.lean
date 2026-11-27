import AspisRRKS81Joint

/-! Joint law of public input, parameterized cut words, and acceptance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS82
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.BinMerkle32Path
open RawCutProverCompiler (Prover experiment Public)
open OracleDecisionFeasibilityCore (Decision)
open AspisRec40.Frames (V)

theorem public_words_accept_law (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover)
    (f : Public → CanonicalCutEnrichedTranscript.Words → Bool → ℚ) :
    lazyMean (RawCutProverCompiler.experiment (AspisRec40.Decision.compiled D d
      (AspisRR.RoundKS79.wordsFromRun node D) P) (V D d)) emptyTable
      (fun run => f run.2.1.1 (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) =
    lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable
      (fun run => f run.2.1.1 (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [AspisRR.RoundKS79.words_compiled_eq_original]
  rw [AspisRec40.Decision.compiled_experiment_eval]

#print axioms public_words_accept_law
end AspisRR.RoundKS82
end
