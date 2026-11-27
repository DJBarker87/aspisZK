import AspisRRKS86Terminal
import AspisR33FailureBound

/-! Clean extraction interface for the canonical nodeC transcript. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS87
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem clean_nodeC (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (hc : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hb : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (hn : ¬ GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (input (canon P) H).statement []
      (transcriptR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
        (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
          (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
          (input (canon P) H)).proof 40).rounds) :
    ∃ _checks : LiteralAcceptanceTerminal.Checks (input (canon P) H).statement
      ((LiteralByteProtocol.protocol D).transcript H (input (canon P) H).statement
        (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
          (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
          (input (canon P) H)).proof 33).rounds,
      ¬ GenericNoHit.hitFrom LiteralClassifier.bad (input (canon P) H).statement []
        ((LiteralByteProtocol.protocol D).transcript H (input (canon P) H).statement
          (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
            (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
            (input (canon P) H)).proof 33).rounds := by
  obtain ⟨_, _, _, _, h⟩ := AspisRR.RoundKS86.canonical_nodeC_checks_or_collision D P H iv Q ha budget
  rcases h with h | h
  · exact False.elim (hc h)
  · rcases h with h | h
    · exact False.elim (hb h)
    · obtain ⟨checks⟩ := h
      exact AspisR33.FailureBound.clean_core D _ H _ _ _ rfl checks hn

#print axioms clean_nodeC
end AspisRR.RoundKS87
end
