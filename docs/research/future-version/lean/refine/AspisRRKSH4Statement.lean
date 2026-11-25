import AspisRRKSW4Statement
import AspisRRKSH3FinalRows

/-! Structural final-row dispatch for the decoder parameterised in both branches. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisRR.RoundKSW4

theorem decR1_none_iff (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State) :
    decR1 node a T = none ↔ RecordedBinaryExperimentBin.dec a T = none := by
  unfold decR1 RecordedBinaryExperimentBin.dec RawAdaptiveLiteralDecoder.decode
  cases hs : RawFullPublicSelection.select a T with
  | none => simp only [Option.bind_none]
  | some pub =>
    simp only [Option.bind_some, RawLiteralDecoderDensity.decode]
    cases hd : RawUnifiedDecoder.decode SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) pub a T <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq]

theorem NodeDecOf_old : NodeDecOf BinMerkle32Path.nodeInput =
    AspisRows40.FinalStarts.decFinal := by
  have hc : AspisRR.RoundKS95.choose BinMerkle32Path.nodeInput =
      LiteralTableWordChoiceBin.choose := by
    funext a T P m
    exact AspisRR.RoundKS95.choose_old a T P m
  have hr : decR1 BinMerkle32Path.nodeInput = RecordedBinaryExperimentBin.dec := by
    unfold decR1 RecordedBinaryExperimentBin.dec
    rw [hc]
  funext a T
  simp only [NodeDecOf, hr, AspisRows40.FinalStarts.decFinal,
    AspisRows40.Starts.decAspis]
  cases RecordedBinaryExperimentBin.dec a T with
  | some r => rfl
  | none =>
    cases AspisRows40.Starts.finalRow a with
    | none => rfl
    | some n => exact congrFun (congrFun (AspisRR.RoundKS95.fin_old n) a) T

theorem NodeDecOf_final (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State) (n : Nat)
    (row : AspisRows40.Starts.finalRow a = some n) :
    NodeDecOf node a T = AspisRR.RoundKS95.fin node n a T := by
  have hn := (decR1_none_iff node a T).mpr
    (AspisRows40.Starts.dec_none_of_finalRow a T n row)
  simp only [NodeDecOf, hn, row]

#print axioms decR1_none_iff
#print axioms NodeDecOf_old
#print axioms NodeDecOf_final
end AspisRR.RoundKSH4
end
