import AspisRRKS88Events
import AspisRRKS91Chain
import AspisRRKS92Base

/-! A nodeC failure above the clean threshold has a charged hit row,
provided the two separately identified collision events do not occur. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS93
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable
attribute [local irreducible] GenericNoHit.hitFrom AspisAcceptance.bad transcriptR33
  HitMass.original AspisRR.RoundKS83.failureObservable ChargePrefix.base ChargePrefix.charged
  AspisRR.RoundKS79.wordsFromRun LiteralByteProtocol.protocol

theorem failure_has_charged_read (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (hc : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hb : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (failure : 1/(2:ℚ)^126 < AspisRR.RoundKS83.failureObservable (input (canon P) H).statement
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
      (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2) :
    let i := (eval H (canon P)).2
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
      (eval H (ChargePrefix.base D P))
    let rs := (transcriptR33 (pr D) i.stored H i.statement
      (RawCutTranscriptRun.proof w i.proof) 40).rounds
    ∃ n, ∃ hn : n < rs.length,
      AspisAcceptance.bad AspisOneTx.decodePairS ⟨i.statement, rs.take n⟩ (rs[n]'hn).1 (rs[n]'hn).2 ∧
      n < 40 ∧ ∃ a,
      firstCell (chainR33 (pr D) i.stored H i.statement i.proof n) = some a ∧
      a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst ∧
      chainR33 (pr D) i.stored H i.statement (RawCutTranscriptRun.proof w i.proof) n =
        chainR33 (pr D) i.stored H i.statement i.proof n := by
  have h := AspisRR.RoundKS88.nodeC_failure_or_events D P H iv Q budget
  dsimp only at h
  have hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (input (canon P) H).statement []
      (transcriptR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
        (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
          (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
          (input (canon P) H)).proof 40).rounds := by
    by_contra hn
    simp only [hc, hb, hn, indicator, if_false, zero_add] at h
    exact (not_lt_of_ge h) failure
  change GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (canon P)).2.statement []
      (transcriptR33 (pr D) (eval H (canon P)).2.stored H (eval H (canon P)).2.statement
        (RawCutTranscriptRun.proof (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
          (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
          (eval H (canon P)).2.proof) 40).rounds at hit
  rw [AspisRR.RoundKS92.words_from_base] at hit
  exact AspisRR.RoundKS91.enriched_hit_chain D P H _ hit

#print axioms failure_has_charged_read
end AspisRR.RoundKS93
end
