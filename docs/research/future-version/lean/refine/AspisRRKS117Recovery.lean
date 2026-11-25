import AspisRRKS117Order
import AspisRRKS116Recovery

/-! Conditional query-row recovery and its connection to commitment-cut words. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS117
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleLeafRecovery AspisR1.BinMerkleRecordedLog
open AspisR1.OraclePortFrozenOrder AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisR1.OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

def RecoveryAtRow (n : Nat) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true →
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q →
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      ∃ frame, firstCell (chainR33 (pr D) (input P H).stored H
        (input P H).statement (input P H).proof n) = some frame ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos))

theorem RecoveryAtRow_31 : RecoveryAtRow 31 = AspisRR.RoundKSW1.RecoveryAt31 := rfl

/-- Row-31 recovery persists into every later row's first-read table. -/
theorem recovery_at_row (n : Nat) (hlo : 31 ≤ n) (hhi : n < 40) : RecoveryAtRow n := by
  by_cases eq : n = 31
  · subst n; exact AspisRR.RoundKS116.recovery_at31
  · intro D P H iv Q ha budget
    obtain ⟨p,q,hp,hq,rec⟩ := AspisRR.RoundKS116.recovery_at31 D P H iv Q ha budget
    obtain ⟨late,hlate,_⟩ := AspisRR.RoundKS105.actual_frame_exists40 separatedNode D P H n hhi
    refine ⟨p,q,hp,hq,?_⟩
    intro k pos hpos
    obtain ⟨early,hearly,found⟩ := rec k pos hpos
    refine ⟨late,hlate,?_⟩
    rcases found with bad | coll | found
    · exact Or.inl bad
    · exact Or.inr (Or.inl coll)
    · by_cases bad : hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
          emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1
      · exact Or.inl bad
      · have order := query_before_later D P H iv Q ha budget bad n (by omega) hhi
        unfold frameAt at order
        rw [AspisRR.RoundKS108.actual_frame_eq_decoder_view D P H 31 (by omega) early hearly,
          AspisRR.RoundKS108.actual_frame_eq_decoder_view D P H n hhi late hlate] at order
        exact Or.inr (AspisRR.RoundKSH2.recovery_later_cut AspisRR.RoundKS23.node iv Q H
          (eval H (HitMass.original D (decision separatedNode) P)) (FS.eval_consistent H _) budget
          early late order _ _ _ _ _ found).symm

#print axioms RecoveryAtRow_31
#print axioms recovery_at_row
end AspisRR.RoundKS117
end
