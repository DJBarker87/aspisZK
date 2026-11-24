import AspisRRKS86Rows

/-! NodeC terminal checks on the canonical re-enriched transcript. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS86
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortReaderPlumbingC6 AspisR1.OraclePortFrozenOrder
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem canonical_nodeC_checks_or_collision (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    ∃ p q, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ∨
       BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P))) ∨
       Nonempty (AspisChecksR33 (input (canon P) H).statement
        (transcriptR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
          (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
            (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
            (input (canon P) H)).proof 40).rounds)) := by
  obtain ⟨p, q, hp, hq, h⟩ := AspisRR.RoundKS79.accepted_nodeC_checks_or_collision D (canon P) H iv Q ha budget
  refine ⟨p, q, hp, hq, ?_⟩
  rw [canonical_rows separatedNode D P H ha p q] at h
  exact h

#print axioms canonical_nodeC_checks_or_collision
end AspisRR.RoundKS86
end
