import AspisRRKS91Chain
import AspisRRKS79Words

/-! Node-parameterized cut words are stable under a consistent trace suffix. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS92
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.BinMerkle32Path
open AspisR33.WordRun AspisR33.WordStability
open RawCutWordsFromView (frameFromView)

theorem words_extended (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State)
    (tail : List (Bytes × State))
    (hc : ∀ q ∈ (Run40 D P H).1 ++ tail, q.2 = H q.1) :
    AspisRR.RoundKS79.wordsFromRun node D (extended D P H tail) =
      AspisRR.RoundKS79.wordsFromRun node D (Run40 D P H) := by
  apply AspisRR.RoundKS79.words_eq_of_cuts node D
  · intro i hi
    have h : i < 33 := by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi; rcases hi with rfl | rfl | rfl <;> omega
    rw [frame_extended D P H tail hc i (by omega), frameFromView_eq40 D P H i (by omega)]
  · intro i hi
    have h : i < 33 := by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi; rcases hi with rfl | rfl | rfl <;> omega
    apply OracleProgramRecording.cut_append_of_read
    rw [frameFromView_eq40 D P H i (by omega)]
    exact frame_read40 D P H i (by omega)

#print axioms words_extended
end AspisRR.RoundKS92
end
