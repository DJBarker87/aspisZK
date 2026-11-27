import AspisRRKS78Checks

/-! Accepted nodeC runs satisfy R33 checks on their actual cut words, or hit a collision event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS78
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisR1.OraclePortReaderPlumbingC6
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

def cutWords (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (p : Parsed) :
    CanonicalCutEnrichedTranscript.Words :=
  CanonicalCutEnrichedTranscript.wordsFromMaps
    (fun n => AspisRR.RoundKS77.cutWord D P H p 0 n.val)
    (fun n => AspisRR.RoundKS77.cutWord D P H p 1 n.val)
    (fun n => AspisRR.RoundKS77.cutWord D P H p 2 n.val)

theorem accepted_cut_checks (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
       BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
       Nonempty (AspisChecksR33 (reached40 D P H).statement
        (reword (cutWords D P H p) (typedRows p q (reached40 D P H))))) := by
  obtain ⟨p,q,hp,hq,selected⟩ := AspisRR.RoundKS77.accepted_selected_words D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  rcases selected with hit | coll | selected
  · exact Or.inl hit
  · exact Or.inr (Or.inl coll)
  · right; right
    have hd := AspisRR.RoundKS20.accepted_decision D (decision separatedNode) P H ha
    apply checks_of_selected H _ _ _ p q separatedNode hp hq hd
      (AspisRR.RoundKS77.cutWord D P H p 0)
      (AspisRR.RoundKS77.cutWord D P H p 1)
      (AspisRR.RoundKS77.cutWord D P H p 2)
    intro k pos hpos
    fin_cases k
    · simpa using selected 0 pos hpos
    · simpa using selected 1 pos hpos
    · simpa using selected 2 pos hpos

#print axioms accepted_cut_checks
end AspisRR.RoundKS78
end
