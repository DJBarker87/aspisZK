import AspisRRKS77Recovery
import AspisRRKS71Cut
import AspisOneTxMergedRecovery

/-! Accepted nodeC openings recover from the commitment cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS77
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

theorem accepted_cut_recovery (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ k : Fin 3, ∀ pos, pos < 22 →
        hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
        BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
        recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
          (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
            (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
          (leaves (tag k.val) (width k.val)
            (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
              (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
          (BinMultiproof.slots 18 (index q k.val pos)) (committedRoot p k.val) =
          some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS71.accepted_cut_or_hit D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos
  obtain ⟨path,root,cut⟩ := paths k pos hpos
  rcases cut with bad | reads
  · exact Or.inl bad
  · right
    have fields := AspisOneTx.leaf_fields_summed _ p (parsedS _ _ p hp).1 k.val pos k.isLt hpos
    obtain ⟨leafEq,hw,hs⟩ := fields
    rw [leafEq] at root reads
    rw [← root]
    exact (recover_of_recorded iv Q H _ (FS.eval_consistent H _) budget _
      (fun _ h => List.mem_of_mem_take h) _ _ _ _ hw hs path reads).symm

#print axioms accepted_cut_recovery
end AspisRR.RoundKS77
end
