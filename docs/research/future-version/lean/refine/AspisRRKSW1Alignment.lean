import AspisRRKS108Frames
import AspisRRKS79Align

/-! Conditional query-row recovery and its connection to commitment-cut words. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSW1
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

/-- The row-31 recovery obligation assigned to the read-order lane. -/
def RecoveryAt31 : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true →
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q →
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      ∃ frame, firstCell (chainR33 (pr D) (input P H).stored H
        (input P H).statement (input P H).proof 31) = some frame ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos))

theorem query_row_recovery_and_cut_words (recovery : RecoveryAt31)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (hbad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1)
    (hcoll : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P))) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) P))) = AspisRR.RoundKS78.cutWords D P H p ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1
          (RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) 31))
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) ∧
      packed p q k.val (index q k.val pos) = AspisRR.RoundKS77.cutWord D P H p k (index q k.val pos) := by
  obtain ⟨p,q,hp,hq,hr⟩ := recovery D P H iv Q ha budget
  obtain ⟨p',q',hp',hq',hs⟩ := AspisRR.RoundKS77.accepted_selected_words D P H iv Q ha budget
  have ep : p' = p := Option.some.inj (hp'.symm.trans hp)
  have eq : q' = q := Option.some.inj (hq'.symm.trans hq)
  subst p'
  subst q'
  rcases hs with hb | hc | hs
  · exact False.elim (hbad hb)
  · exact False.elim (hcoll hc)
  refine ⟨p,q,hp,hq,AspisRR.RoundKS79.nodeC_words_align D P H p q ha hp hq,?_⟩
  intro k pos hpos
  obtain ⟨frame,hframe,h⟩ := hr k pos hpos
  rcases h with hb | hc | h
  · exact False.elim (hbad hb)
  · exact False.elim (hcoll hc)
  · constructor
    · rw [AspisRR.RoundKS108.actual_frame_eq_decoder_view D P H 31 (by omega) frame hframe]
      exact h
    · exact hs k pos hpos

theorem selected_table_word_eq_cut_word (recovery : RecoveryAt31)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (hbad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1)
    (hcoll : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P))) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1
          (RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) 31))
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val)).map Prod.fst =
      AspisRR.RoundKS77.cutWord D P H p k (index q k.val pos) := by
  obtain ⟨p,q,hp,hq,_,hr⟩ := query_row_recovery_and_cut_words recovery D P H iv Q ha budget hbad hcoll
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos
  let m := fun i => (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
    (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1
      (RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) 31))
    (tag k.val) (width k.val) (BinMultiproof.slots 18 i) (committedRoot p k.val)).map Prod.fst
  have hpick : packed p q k.val (index q k.val pos) = m (index q k.val pos) := by
    apply OraclePortPackedChoiceC4.packed_agrees p q k.val m _ pos hpos
    intro j hj
    simp only [m, (hr k j hj).1, Option.map_some]
  exact hpick.symm.trans (hr k pos hpos).2

#print axioms selected_table_word_eq_cut_word

#print axioms query_row_recovery_and_cut_words
end AspisRR.RoundKSW1
end
