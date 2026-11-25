import AspisRRKSH4Statement
import R1BackgroundOutputMap

/-! Retarget final-branch completion without changing its parser or oracle reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1

private def eraseOutput (out : RawLiteralDecoderDensity.LiteralOutput) :
    RawLiteralDecoderDensity.Output :=
  (LiteralTranscript.erasePrefix out.1, LiteralTranscript.erase out.2.1, out.2.2)

private theorem erase_restore (choose : LiteralDecoderEnrichment.ErasedPrefix →
    LiteralDecoderEnrichment.ErasedMessage → CanonicalCutEnrichedTranscript.Words)
    (out : RawLiteralDecoderDensity.Output) :
    eraseOutput (RawLiteralDecoderDensity.restore choose out) = out := by
  simp only [eraseOutput, RawLiteralDecoderDensity.restore,
    LiteralDecoderEnrichment.erase_prefix, LiteralDecoderEnrichment.erase_message]

/-- Successful legacy final following determines the erased output. Replacing
its word chooser restores exactly that output with the supplied node grammar. -/
theorem fin_retarget_follow (node : BinMerkle32Path.Children → Bytes)
    (n : Nat) (a : Bytes) (T : Table Bytes State) (tr : List (Bytes × State))
    (own : BS Bytes State (List State)) (pend : List (Bytes × Option State))
    (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput)
    (out : RawLiteralDecoderDensity.LiteralOutput)
    (decoded : AspisRows40.FinalByte.fin n a T = some (own,pend,g))
    (followed : bfollow g tr own pend T = some out) :
    ∃ g', AspisRR.RoundKS95.fin node n a T = some (own,pend,g') ∧
      bfollow g' tr own pend T = some
        (RawLiteralDecoderDensity.restore (AspisRR.RoundKS95.choose node a T) (eraseOutput out)) := by
  unfold AspisRows40.FinalByte.fin at decoded
  cases hs : RawPublicSelectionLift.select AspisRows40.FinalByte.L
      (AspisRows40.FinalByte.select n) a T with
  | none => simp only [hs,Option.bind_none,reduceCtorEq] at decoded
  | some pub =>
    simp only [hs,Option.bind_some] at decoded
    cases hr : (CanonicalRawTrace.decode AspisRows40.FinalByte.L a).bind
        (fun ac => AspisRows40.FinalByte.atCanonical pub n ac T) with
    | none => simp only [hr,Option.map_none,reduceCtorEq] at decoded
    | some r =>
      rcases r with ⟨bs,bp,bg⟩
      simp only [hr,Option.map_some,Option.some.injEq,Prod.mk.injEq] at decoded
      rcases decoded with ⟨rfl,rfl,rfl⟩
      rw [BackgroundOutputMap.bfollow_map] at followed
      obtain ⟨raw,hraw,hout⟩ := Option.map_eq_some_iff.mp followed
      have erased : eraseOutput out = raw := by rw [← hout]; exact erase_restore _ raw
      refine ⟨fun x xs => RawLiteralDecoderDensity.restore
        (AspisRR.RoundKS95.choose node a T) (bg x xs), ?_, ?_⟩
      · simp only [AspisRR.RoundKS95.fin,hs,Option.bind_some,hr,Option.map_some]
      · rw [BackgroundOutputMap.bfollow_map,hraw,Option.map_some,erased]

#print axioms fin_retarget_follow
end AspisRR.RoundKSH4
end
