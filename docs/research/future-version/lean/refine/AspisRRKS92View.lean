import AspisRRKS92Words

/-! Node-parameterized word recovery ignores the submitted row 33. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS92
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.BinMerkle32Path AspisR33
open RawCutWordsFromView (frameFromView)

theorem words_sameView33 (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (v v' : RawCutProverCompiler.RunView) (h : SameView33 v v') :
    AspisRR.RoundKS79.wordsFromRun node D v = AspisRR.RoundKS79.wordsFromRun node D v' := by
  apply AspisRR.RoundKS79.words_eq_of_cuts node D
  · intro i hi
    have hn : i < 33 := by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi; rcases hi with rfl | rfl | rfl <;> omega
    unfold frameFromView RawCutWordsFromView.frame
    rw [h.1, h.2.1, r1_chain_ignore33 D _ _ _ _ h.2.2.1 i hn]
  · intro i hi
    rw [h.1]

#print axioms words_sameView33
end AspisRR.RoundKS92
end
