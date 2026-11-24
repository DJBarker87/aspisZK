import AspisRRKS99Decoder
import AspisRRKS77CutRecovery
import AspisRRKS70Chain

/-! Recovery at any recorded frame that predicts the accepted root. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS100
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

theorem accepted_prediction_recovery (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ (frame : Bytes) (j : Fin 5),
      Read (eval H (HitMass.original D (decision separatedNode) P)).1 frame →
      AspisRR.RoundKS60.nodeCTarget j frame = some (committedRoot p k.val) →
      hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS70.accepted_path_prediction D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos frame j fr target
  obtain ⟨path,root,rec⟩ := paths k.val k.isLt pos hpos
  rcases rec frame j fr target with bad | reads
  · exact Or.inl bad
  · right
    have fields := AspisOneTx.leaf_fields_summed _ p (parsedS _ _ p hp).1 k.val pos k.isLt hpos
    obtain ⟨leafEq,hw,hs⟩ := fields
    rw [leafEq] at root reads
    have recovered := AspisRR.RoundKS77.recover_of_recorded iv Q H _ (FS.eval_consistent H _) budget
      (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
      (fun _ h => List.mem_of_mem_take h) _ _ _ _ hw hs path reads
    rcases recovered with found | bad
    · have found' := found
      rw [root] at found'
      exact (AspisRR.RoundKS98.decoder_recovery_later AspisRR.RoundKS23.node iv Q H _
        (FS.eval_consistent H _) budget frame frame (fun _ h => h) _ _ _ _ _ found').symm
    · exact Or.inl bad

#print axioms accepted_prediction_recovery
end AspisRR.RoundKS100
end
