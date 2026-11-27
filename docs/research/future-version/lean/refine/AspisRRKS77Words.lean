import AspisRRKS77CutRecovery

/-! Selected packed words agree with the nodeC commitment-cut map. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS77
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkleLeafRecovery AspisR1.BinMerkleRecordedLog
open AspisR1.OraclePortFrozenOrder AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

def cutWord (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (p : Parsed) (k : Fin 3) (i : Nat) : Option Bytes :=
  (recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
      (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
        (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
    (leaves (tag k.val) (width k.val)
      (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
        (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
    (BinMultiproof.slots 18 i) (committedRoot p k.val)).map Prod.fst

theorem accepted_selected_words (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
       BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
       ∀ k : Fin 3, ∀ pos, pos < 22 →
          packed p q k.val (index q k.val pos) = cutWord D P H p k (index q k.val pos)) := by
  obtain ⟨p,q,hp,hq,recovery⟩ := accepted_cut_recovery D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  by_cases hit : hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1
  · exact Or.inl hit
  · right
    by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P))
    · exact Or.inl coll
    · right
      intro k pos bound
      apply OraclePortPackedChoiceC4.packed_agrees p q k.val (cutWord D P H p k) _ pos bound
      intro j hj
      rcases recovery k j hj with bad | bad | result
      · exact False.elim (hit bad)
      · exact False.elim (coll bad)
      · simp only [cutWord, result, Option.map_some]

#print axioms accepted_selected_words
end AspisRR.RoundKS77
end
