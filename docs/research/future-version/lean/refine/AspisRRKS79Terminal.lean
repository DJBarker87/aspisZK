import AspisRRKS79Align

/-! The accepted nodeC terminal arm, on the parameterized run words. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS79
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortReaderPlumbingC6
open AspisR1.OraclePortFrozenOrder
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem accepted_nodeC_checks_or_collision (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
       BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
       Nonempty (AspisChecksR33 (reached40 D P H).statement
        (reword (wordsFromRun AspisRR.RoundKS23.node D
          (view (eval H (HitMass.original D (decision separatedNode) P))))
          (typedRows p q (reached40 D P H))))) := by
  obtain ⟨p,q,hp,hq,result⟩ := AspisRR.RoundKS78.accepted_cut_checks D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  rw [nodeC_words_align D P H p q ha hp hq]
  exact result

#print axioms accepted_nodeC_checks_or_collision
end AspisRR.RoundKS79
end
