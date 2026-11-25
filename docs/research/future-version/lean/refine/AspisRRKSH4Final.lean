import AspisRRKSH4Actual
import AspisRRKSH4Follow
import AspisRRKSH4Statement
import AspisRRKSH3Order
import AspisRRKS117Order
import AspisRRKS116Recovery

/-! Complete final-frame word choice using the proved query exit link. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSH4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open RawCutWordsFromView (frameFromView)

theorem accepted_final_restoration (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n a, 33 ≤ n → n < 40 →
    firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
    RawLiteralDecoderDensity.restore
      (AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a))
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n),
        LiteralTranscript.erase (effectiveMessage D i.stored H i.statement i.proof n),
        (eval H (chainR33 (pr D) i.stored H i.statement i.proof n).toProgram).2) =
      (transcriptR33 (pr D) i.stored H i.statement (enrich w i).proof n,
        effectiveMessage D i.stored H i.statement (enrich w i).proof n,
        (eval H (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n).toProgram).2) := by
  dsimp only
  intro n a hlo hhi hfirst
  let i := input (canon P) H
  let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
    (view (eval H (HitMass.original D (decision separatedNode) (canon P))))
  have hc := accepted_final_choose D P H iv Q accepted budget clean collision n a hlo hhi hfirst
  have shape := AspisRR.RoundKSH3.accepted_final_shape D P H iv Q accepted budget clean collision
  dsimp only at shape
  have late : FinalLiteral.LateLiteral i.proof := by
    have hp := AspisRR.RoundKS117.accepted_late_payload D (canon P) H accepted
    change FinalShape.LatePayload (eval H (canon P)).2.proof at hp
    rw [canon_eval] at hp
    change FinalLiteral.LateLiteral (eval H (canon P)).2.proof
    rw [canon_eval]
    exact FinalLiteral.lateLiteral_of_canon _ hp
  have hp := FinalLegacy.actual_prefix40 D i.stored H i.statement i.proof
    ⟨shape.2.1.1,late⟩ w n (by omega)
  have hround : (LiteralTranscript.erasePrefix
      (transcriptR33 (pr D) i.stored H i.statement i.proof n)).round = n := by
    rw [LiteralTranscript.erasePrefix_round]
    change (transcriptR33 (pr D) i.stored H i.statement i.proof n).rounds.length = n
    exact transcript_length _ _ _ _ _ _
  obtain ⟨b,hm⟩ := FinalLiteral.effective_lateLiteral D i.stored H i.statement i.proof late n hlo hhi
  have hm' : effectiveMessage D i.stored H i.statement i.proof n = .payload b := by
    rw [effectiveMessage_eq]; exact hm
  change RawLiteralDecoderDensity.restore _ _ =
    (transcriptR33 (pr D) i.stored H i.statement (RawCutTranscriptRun.proof w i.proof) n,
      effectiveMessage D i.stored H i.statement (RawCutTranscriptRun.proof w i.proof) n,
      (eval H (chainR33 (pr D) i.stored H i.statement (RawCutTranscriptRun.proof w i.proof) n).toProgram).2)
  rw [transcript_enrich, AspisR33.FinalDecoding.message_enriched,
    AspisR33.FinalDecoding.chain_enriched]
  unfold RawLiteralDecoderDensity.restore
  dsimp only
  rw [hc, hp, hround, hm']
  simp only [LiteralTranscript.erase, LiteralDecoderEnrichment.message,
    if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 30 by omega),
    CanonicalCutEnrichedTranscript.enrichMessage]
  rfl

theorem accepted_NodeDec_dispatch (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n a, 33 ≤ n → n < 40 →
    firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
    ∀ T, AspisRR.RoundKSW4.NodeDec a T = AspisRR.RoundKS95.fin AspisRR.RoundKS23.node n a T := by
  dsimp only
  intro n a hlo hhi hfirst T
  have row := (AspisRR.RoundKSH3.accepted_final_dispatch D P H iv Q
    accepted budget clean collision n a hlo hhi hfirst).1
  exact NodeDecOf_final AspisRR.RoundKS23.node a T n row

#print axioms accepted_final_restoration
#print axioms accepted_NodeDec_dispatch
end AspisRR.RoundKSH4
end
