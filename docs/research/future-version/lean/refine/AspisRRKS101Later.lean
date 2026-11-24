import AspisRRKS100Prediction

/-! Accepted openings persist to any later first-occurrence cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS101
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

theorem accepted_later_recovery (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ (frame : Bytes),
      firstIdx (AspisRR.RoundKS71.frames40 separatedNode D P H k)
          (eval H (HitMass.original D (decision separatedNode) P)).1 ≤
        firstIdx frame (eval H (HitMass.original D (decision separatedNode) P)).1 →
      hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) := by
  obtain ⟨p,q,hp,hq,rec⟩ := AspisRR.RoundKS77.accepted_cut_recovery D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos frame order
  rcases rec k pos hpos with hit | coll | found
  · exact Or.inl hit
  · exact Or.inr (Or.inl coll)
  · exact Or.inr (AspisRR.RoundKS99.decoder_recovery_of_first_order AspisRR.RoundKS23.node
      iv Q H _ (FS.eval_consistent H _) budget _ frame order _ _ _ _ _ found).symm

#print axioms accepted_later_recovery
end AspisRR.RoundKS101
end
