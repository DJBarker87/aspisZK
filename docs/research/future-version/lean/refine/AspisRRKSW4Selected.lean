import AspisRRKSH2Recovery
import AspisRRKS116Recovery

/-! Query-row selected-word alignment persists at every later ordered cut. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSW4
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local irreducible] HitMass.original AspisRR.RoundKS14.decision

theorem selected_table_word_eq_cut_word_later (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (hbad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1)
    (hcoll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) P))) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ late, Before (eval H (HitMass.original D (decision separatedNode) P)).1
        (RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) 31) late →
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 late)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val)).map Prod.fst =
          AspisRR.RoundKS77.cutWord D P H p k (index q k.val pos) := by
  obtain ⟨p,q,hp,hq,_,hr⟩ := AspisRR.RoundKSW1.query_row_recovery_and_cut_words
    AspisRR.RoundKS116.recovery_at31 D P H iv Q ha budget hbad hcoll
  refine ⟨p,q,hp,hq,?_⟩
  intro late order k pos hpos
  let m := fun j => (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
    (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 late)
    (tag k.val) (width k.val) (BinMultiproof.slots 18 j) (committedRoot p k.val)).map Prod.fst
  have hpick : packed p q k.val (index q k.val pos) = m (index q k.val pos) := by
    apply OraclePortPackedChoiceC4.packed_agrees p q k.val m _ pos hpos
    intro j hj
    have hjfound := (AspisRR.RoundKSH2.recovery_later_cut AspisRR.RoundKS23.node iv Q H
      (eval H (HitMass.original D (decision separatedNode) P)) (FS.eval_consistent H _) budget
      _ late order _ _ _ _ _ (hr k j hj).1).resolve_right hcoll
    simp only [m, hjfound, Option.map_some]
  exact hpick.symm.trans (hr k pos hpos).2

#print axioms selected_table_word_eq_cut_word_later
end AspisRR.RoundKSW4
end
