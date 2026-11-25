import AspisRRKSH3Shape
import AspisRRKSW3Statement

/-! The actual enriched final frames select the final decoder branch. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH3
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem accepted_final_dispatch (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n a, 33 ≤ n → n < 40 →
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
      AspisRows40.Starts.finalRow a = some n ∧
      ∀ T, AspisRows40.FinalStarts.decFinal a T = AspisRows40.FinalByte.fin n a T := by
  dsimp only
  have shape := accepted_final_shape D P H iv Q accepted budget clean collision
  dsimp only at shape
  intro n a hlo hhi hfirst
  have hc := FinalLegacy.chain_firstCell_eq40 D (input (canon P) H).stored H
    (input (canon P) H).statement _ shape.2.2.2.2.2 n hhi
  rw [AspisRec40.FinalLegacy.legacy_firstCell _ _ _ n (by omega) (by omega) (by omega),
    hfirst] at hc
  have hrow : AspisRows40.Starts.finalRow a = some n := by
    rw [Option.some.inj hc]
    unfold UnifiedSteps.address
    rw [AspisRows40.Starts.finalRow_absorb _ n hhi, if_pos hlo]
  exact ⟨hrow, fun T => AspisRows40.Starts.decAspis_final _ _ _ n hrow⟩

theorem accepted_final_prefix_restore (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ (W : CanonicalCutEnrichedTranscript.Words) n, n ≤ 40 →
      LiteralDecoderEnrichment.restorePrefix W (LiteralTranscript.erasePrefix
        (transcriptR33 (pr D) i.stored H i.statement (enrich w i).proof n)) =
      CanonicalCutEnrichedTranscript.enrichPrefix W
        (transcriptR33 (pr D) i.stored H i.statement (enrich w i).proof n) := by
  dsimp only
  have shape := accepted_final_shape D P H iv Q accepted budget clean collision
  dsimp only at shape
  intro W n hn
  exact FinalLegacy.actual_prefix40 D _ H _ _ shape.2.2.2.2.2 W n hn

#print axioms accepted_final_dispatch
#print axioms accepted_final_prefix_restore
end AspisRR.RoundKSH3
end
