import AspisRRKSW3Statement
import AspisRRKS95Decoder

/-! Audit the low-row branch of the required decoder before word transport. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSW3
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

/-- Changing only the final-row component cannot change an R1 decoding. -/
theorem r1_branch_unchanged (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State)
    (h : RecordedBinaryExperimentBin.dec a T ≠ none) :
    AspisRR.RoundKS95.decoder node a T = AspisRows40.FinalStarts.decFinal a T ∧
      AspisRows40.FinalStarts.decFinal a T =
        RawAdaptiveLiteralDecoder.decode RawFullPublicSelection.select
          (AspisRR.RoundKS95.choose BinMerkle32Path.nodeInput) a T := by
  constructor
  · exact (AspisRows40.Starts.decAspis_of_r1 _ a T h).trans
      (AspisRows40.Starts.decAspis_of_r1 _ a T h).symm
  · have hc : AspisRR.RoundKS95.choose BinMerkle32Path.nodeInput = LiteralTableWordChoiceBin.choose := by
      funext a T P m
      exact AspisRR.RoundKS95.choose_old a T P m
    rw [hc]
    exact AspisRows40.Starts.decAspis_of_r1 _ a T h

/-- Every successful low-branch follow restores metadata using the legacy chooser. -/
theorem r1_follow_restores_legacy (a : Bytes) (T : Table Bytes State)
    (tr : List (Bytes × State)) (own : BS Bytes State (List State))
    (pend : List (Bytes × Option State))
    (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput)
    (out : RawLiteralDecoderDensity.LiteralOutput)
    (hd : RecordedBinaryExperimentBin.dec a T = some (own, pend, g))
    (hf : bfollow g tr own pend T = some out) :
    ∃ raw : RawLiteralDecoderDensity.Output,
      RawLiteralDecoderDensity.restore (LiteralTableWordChoiceBin.choose a T) raw = out := by
  unfold RecordedBinaryExperimentBin.dec RawAdaptiveLiteralDecoder.decode at hd
  cases hp : RawFullPublicSelection.select a T with
  | none => simp only [hp, Option.bind_none, reduceCtorEq] at hd
  | some pub =>
    simp only [hp, Option.bind_some] at hd
    unfold RawLiteralDecoderDensity.decode at hd
    cases hu : RawUnifiedDecoder.decode SelectedTranscriptParams.params
        (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) pub a T with
    | none => simp only [hu, Option.map_none, reduceCtorEq] at hd
    | some r =>
      rcases r with ⟨bs, bp, bg⟩
      simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl⟩
      rw [BackgroundOutputMap.bfollow_map] at hf
      obtain ⟨raw, _, restored⟩ := Option.map_eq_some_iff.mp hf
      exact ⟨raw, restored⟩

#print axioms r1_branch_unchanged
#print axioms r1_follow_restores_legacy
end AspisRR.RoundKSW3
end
