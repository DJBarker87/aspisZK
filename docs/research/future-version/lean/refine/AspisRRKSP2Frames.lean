import AspisRRKSP2Statement
import AspisRRKS105Frame

/-! The frame-alignment obligation and actual-run frame reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSP2
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

def EnrichedFramesActual : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    run.2.2 = true →
    ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1 →
    ¬ BinCombinedMerkleCollision.Coll iv Q run →
    ∀ n, n < 40 →
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) =
        firstCell (chainR33 (pr D) i.stored H i.statement i.proof n)

theorem actual_frame_read (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (n : Nat) (hn : n < 40) :
    ∃ a, firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement (input (canon P) H).proof n) = some a ∧
      a ∈ (eval H (HitMass.original D (decision separatedNode) (canon P))).1.map Prod.fst := by
  exact AspisRR.RoundKS105.actual_frame_exists40 separatedNode D (canon P) H n hn

theorem enriched_frame_read (align : EnrichedFramesActual)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (accept : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (hc : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hb : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (n : Nat) (hn : n < 40) :
    ∃ a, firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement
      (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (input (canon P) H)).proof n) = some a ∧
      a ∈ (eval H (HitMass.original D (decision separatedNode) (canon P))).1.map Prod.fst := by
  obtain ⟨a, ha, hr⟩ := actual_frame_read D P H n hn
  exact ⟨a, (align D P H iv Q accept hc hb n hn).trans ha, hr⟩

#print axioms enriched_frame_read
#print axioms EnrichedFramesActual
#print axioms actual_frame_read
end AspisRR.RoundKSP2
end
