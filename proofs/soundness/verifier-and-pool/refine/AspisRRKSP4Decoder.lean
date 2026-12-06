import AspisRRKSW4Statement

/-! Compatibility and structural dispatch for the shared node decoder. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSP4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisRR.RoundKSW4

theorem NodeDecOf_old : NodeDecOf BinMerkle32Path.nodeInput =
    AspisRows40.FinalStarts.decFinal := by
  have hc : AspisRR.RoundKS95.choose BinMerkle32Path.nodeInput = LiteralTableWordChoiceBin.choose := by
    funext a T P m
    exact AspisRR.RoundKS95.choose_old a T P m
  have hf : AspisRR.RoundKS95.fin BinMerkle32Path.nodeInput = AspisRows40.FinalByte.fin :=
    funext AspisRR.RoundKS95.fin_old
  funext a T
  simp only [NodeDecOf, decR1, hc, hf, AspisRows40.FinalStarts.decFinal,
    AspisRows40.Starts.decAspis, RecordedBinaryExperimentBin.dec]
  rfl

theorem NodeDecOf_of_low (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State) (low : AspisRows40.Starts.finalRow a = none) :
    NodeDecOf node a T = decR1 node a T := by
  unfold NodeDecOf
  cases h : decR1 node a T <;> simp only [low]

theorem NodeDecOf_of_success (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State) (success : decR1 node a T ≠ none) :
    NodeDecOf node a T = decR1 node a T := by
  unfold NodeDecOf
  cases h : decR1 node a T with
  | none => exact (success h).elim
  | some r => rfl

#print axioms NodeDecOf_old
#print axioms NodeDecOf_of_low
#print axioms NodeDecOf_of_success
end AspisRR.RoundKSP4
end
