import AspisRRKS101Later

/-! Recovery at a recorded frame, with the remaining early-frame prediction case exposed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS102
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

theorem accepted_frame_recovery_or_early_unpredicted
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
      (firstIdx frame (eval H (HitMass.original D (decision separatedNode) P)).1 <
       firstIdx (AspisRR.RoundKS71.frames40 separatedNode D P H k)
         (eval H (HitMass.original D (decision separatedNode) P)).1 ∧
       ∀ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j frame ≠ some (committedRoot p k.val)) := by
  obtain ⟨p,q,hp,hq,later⟩ := AspisRR.RoundKS101.accepted_later_recovery D P H iv Q ha budget
  obtain ⟨p',q',hp',hq',predict⟩ := AspisRR.RoundKS100.accepted_prediction_recovery D P H iv Q ha budget
  have ep : p' = p := Option.some.inj (hp'.symm.trans hp)
  have eq : q' = q := Option.some.inj (hq'.symm.trans hq)
  subst p'
  subst q'
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos frame read
  by_cases order : firstIdx (AspisRR.RoundKS71.frames40 separatedNode D P H k)
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤
    firstIdx frame (eval H (HitMass.original D (decision separatedNode) P)).1
  · rcases later k pos hpos frame order with hit | coll | found
    · exact Or.inl hit
    · exact Or.inr (Or.inl coll)
    · exact Or.inr (Or.inr (Or.inl found))
  · by_cases target : ∃ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j frame = some (committedRoot p k.val)
    · obtain ⟨j,hj⟩ := target
      rcases predict k pos hpos frame j read hj with hit | coll | found
      · exact Or.inl hit
      · exact Or.inr (Or.inl coll)
      · exact Or.inr (Or.inr (Or.inl found))
    · exact Or.inr (Or.inr (Or.inr ⟨Nat.lt_of_not_ge order, fun j hj => target ⟨j,hj⟩⟩))

#print axioms accepted_frame_recovery_or_early_unpredicted
end AspisRR.RoundKS102
end
