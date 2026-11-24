import AspisRRKS102Frame

/-! A remaining early-frame case is a read inside the commitment cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS103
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

theorem accepted_frame_recovery_or_prior_read
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ (frame : Bytes),
      Read (eval H (HitMass.original D (decision separatedNode) P)).1 frame →
      hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) ∨
      (Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
        (AspisRR.RoundKS71.frames40 separatedNode D P H k)) frame ∧
       ∀ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j frame ≠ some (committedRoot p k.val)) := by
  obtain ⟨p,q,hp,hq,result⟩ := AspisRR.RoundKS102.accepted_frame_recovery_or_early_unpredicted D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos frame read
  rcases result k pos hpos frame read with hit | coll | found | early
  · exact Or.inl hit
  · exact Or.inr (Or.inl coll)
  · exact Or.inr (Or.inr (Or.inl found))
  · exact Or.inr (Or.inr (Or.inr ⟨(BinRawByteCutRecovery.read_cut_iff _ _ _).mpr ⟨read, early.1⟩, early.2⟩))

#print axioms accepted_frame_recovery_or_prior_read
end AspisRR.RoundKS103
end
