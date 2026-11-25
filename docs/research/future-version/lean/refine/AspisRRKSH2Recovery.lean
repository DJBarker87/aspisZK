import AspisRRKS114Statement
import AspisRRKSW1Alignment
import AspisRRKS112CommitRecovery

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH2
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleLeafRecovery AspisR1.BinMerkleRecordedLog
open AspisR1.OraclePortFrozenOrder AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisR1.OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

/-- Recovery persists between ordered cuts of a consistent recorded oracle run. -/
theorem recovery_later_cut {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (early late : Bytes)
    (order : Before v.1 early late) (tag : BinMerkle32Path.Byte) (width : Nat)
    (slots : List (Fin 2)) (root : State) (data : BinMerkleLeafRecovery.LeafData)
    (found : AspisRR.RoundKS95.recoverFromTable node (tableBefore emptyTable v.1 early)
      tag width slots root = some data) :
    AspisRR.RoundKS95.recoverFromTable node (tableBefore emptyTable v.1 late)
      tag width slots root = some data ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr coll
  · have eq := (AspisRR.RoundKS97.recovery_or_collision node iv Q H v consistent budget
      early tag width slots root).resolve_right coll
    have cutfound : BinMerkleLeafRecovery.recover
        (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut v.1 early))
        (BinMerkleRecordedLog.leaves tag width (BinRawByteCutRecovery.cut v.1 early))
        slots root = some data := by
      change BinMerkleLeafRecovery.recover _ _ slots root = some data at found
      exact eq.symm.trans found
    exact AspisRR.RoundKS99.decoder_recovery_of_first_order node iv Q H v consistent budget
      early late (Nat.le_of_lt order.2) tag width slots root data cutfound

theorem recovery_at_31 (order : AspisRR.RoundKS114.CommitBeforeQuery) :
    AspisRR.RoundKSW1.RecoveryAt31 := by
  intro D P H iv Q ha budget
  obtain ⟨p,q,hp,hq,rec⟩ := AspisRR.RoundKS112.accepted_commitment_row_recovery D P H iv Q ha budget
  obtain ⟨frame,hframe,_⟩ := AspisRR.RoundKS105.actual_frame_exists40 separatedNode D P H 31 (by omega)
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos
  refine ⟨frame,hframe,?_⟩
  by_cases bad : hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1
  · exact Or.inl bad
  · have before := order D P H iv Q ha budget bad k
    have eqframe : RawCutWordsFromView.frameFromView D
        (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) 31 = frame := by
      rw [AspisRR.RoundKS71R33.frame_eq40 separatedNode D P H 31 (by omega),
        AspisRec40.Frames.frame_eq]
      change (firstCell ((AspisRows40.Protocol.protocol D).chain H (eval H P).2.statement
        (effectiveProof D (eval H P).2.stored H (eval H P).2.statement (eval H P).2.proof) 31)).getD [] = frame
      rw [← chain_effective, hframe]
      rfl
    rcases rec k pos hpos with hb | hc | found
    · exact Or.inl hb
    · exact Or.inr (Or.inl hc)
    · rw [eqframe] at before
      exact Or.inr (recovery_later_cut AspisRR.RoundKS23.node iv Q H _
        (FS.eval_consistent H _) budget _ frame before _ _ _ _ _ found).symm

#print axioms recovery_later_cut
#print axioms recovery_at_31
end AspisRR.RoundKSH2
end
