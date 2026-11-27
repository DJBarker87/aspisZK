import AspisRRKS79Words

/-! Compiler replay preserves the node-parameterized cut words. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS79
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.BinMerkle32Path RawCutWordsFromView
open RawCutProverCompiler (Prover experiment)
open OracleDecisionFeasibilityCore (Decision)
open AspisRec40.Frames (V frameFromView_eq frame_read commitment_cut_eq)

theorem words_compiled_eq_original (node : Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) :
    wordsFromRun node D (eval H (RawCutProverCompiler.experiment
      (AspisRec40.Decision.compiled D d (wordsFromRun node D) P) (V D d))) =
    wordsFromRun node D (eval H (RawCutProverCompiler.experiment P (V D d))) := by
  let original := eval H (RawCutProverCompiler.experiment P (V D d))
  let annotated := eval H (RawCutProverCompiler.experiment
    (AspisRec40.Decision.compiled D d (wordsFromRun node D) P) (V D d))
  have hpub : annotated.2.1.1 = original.2.1.1 := by
    dsimp only [annotated, original]
    rw [AspisRec40.Decision.compiled_experiment_eval]
  have hproof : annotated.2.1.2 =
      RawCutTranscriptRun.proof (wordsFromRun node D original) original.2.1.2 := by
    dsimp only [annotated, original]
    rw [AspisRec40.Decision.compiled_experiment_eval]
  apply words_eq_of_cuts node D annotated original
  · intro row hr
    have hrow : row < 33 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> omega
    rw [frameFromView_eq D d
      (AspisRec40.Decision.compiled D d (wordsFromRun node D) P) H row (by omega),
      frameFromView_eq D d P H row (by omega)]
    change frame D H annotated.2.1.1 annotated.2.1.2 row =
      frame D H original.2.1.1 original.2.1.2 row
    rw [hpub, hproof]
    exact congrArg (fun s => (firstCell s).getD [])
      (RawCutTranscriptRun.chain_eq D (wordsFromRun node D original)
        H original.2.1.1 original.2.1.2 row)
  · intro row hr
    have hrow : row < 33 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> omega
    have hf : Read original.1 (frameFromView D original row) := by
      rw [frameFromView_eq D d P H row (by omega)]
      exact frame_read D d P H row (by omega)
    exact commitment_cut_eq D d (wordsFromRun node D) P H _ hf

#print axioms words_compiled_eq_original
end AspisRR.RoundKS79
end
