import AspisRRKS103PriorRead
import AspisRRKS105Frame

/-! Recovery alternatives for actual R33 row frames through row 39. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS106
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleLeafRecovery AspisR1.BinMerkleRecordedLog
open AspisR1.OraclePortFrozenOrder AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem accepted_actual_row_recovery_or_prior_read
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ (row : Nat), row < 40 →
      ∃ frame, firstCell (chainR33 (pr D) (input P H).stored H
        (input P H).statement (input P H).proof row) = some frame ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) ∨
      (Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
        (AspisRR.RoundKS71.frames40 separatedNode D P H k)) frame ∧
       ∀ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j frame ≠ some (committedRoot p k.val))) := by
  obtain ⟨p,q,hp,hq,result⟩ := AspisRR.RoundKS103.accepted_frame_recovery_or_prior_read D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos row hrow
  obtain ⟨frame,hfirst,hread⟩ := AspisRR.RoundKS105.actual_frame_exists40 separatedNode D P H row hrow
  exact ⟨frame,hfirst,result k pos hpos frame hread⟩

#print axioms accepted_actual_row_recovery_or_prior_read
end AspisRR.RoundKS106
end
