import AspisRRKS77CutRecovery
import AspisRRKS48Rows

/-! The cut recovery and arithmetic checks share the actual parsed rows. -/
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
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortReaderPlumbingC6
open AspisR1.OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Checks AspisR33.Run AspisR33.Checked AspisRR.RoundKS14

theorem accepted_aligned_cut_recovery (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    ∃ p q i, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      (eval H (mergedAll separatedNode p q)).2 = true ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D (canon P) H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D (canon P) H)) i = true ∧
      reword (BinCompiledRunWordStability.wordsFromRun D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (typedRows p q (reached40 D (canon P) H)) = rows40 D (decision separatedNode) (canon P) H ∧
      ∀ k : Fin 3, ∀ pos, pos < 22 →
        hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ∨
        BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P))) ∨
        recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
          (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) (canon P))).1
            (AspisRR.RoundKS71.frames40 separatedNode D (canon P) H k)))
          (leaves (tag k.val) (width k.val)
            (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) (canon P))).1
              (AspisRR.RoundKS71.frames40 separatedNode D (canon P) H k)))
          (BinMultiproof.slots 18 (index q k.val pos)) (committedRoot p k.val) =
          some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) := by
  obtain ⟨p,q,i,hp,hq,hm,hi,hv,rows⟩ := AspisRR.RoundKS48.accepted_aligned D P H ha
  obtain ⟨p',q',hp',hq',recovery⟩ := accepted_cut_recovery D (canon P) H iv Q ha budget
  have eqp : p' = p := Option.some.inj (hp'.symm.trans hp)
  have eqq : q' = q := Option.some.inj (hq'.symm.trans hq)
  subst p'
  subst q'
  exact ⟨p,q,i,hp,hq,hm,hi,hv,rows,recovery⟩

#print axioms accepted_aligned_cut_recovery
end AspisRR.RoundKS77
end
