import AspisRRKSH4Words
import AspisRRKSH4Statement
import AspisRRKSH3Order
import AspisRRKS115Order
import AspisRRKS116Recovery

/-! Complete final-frame word choice, conditional only on the named query exit link. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSH4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open RawCutWordsFromView (frameFromView)

/-- Exact target of RoundKS117.query_before_rho. -/
def QueryBeforeRho : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true →
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q →
    ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 →
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (AspisRR.RoundKS115.frame D P H 31) (AspisRR.RoundKS115.frame D P H 32)

private theorem effective_frame_early (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (n : Nat) (hn : n < 33) :
    frameFromView D (WordRun.Run40 D P H) n = AspisRR.RoundKS115.frame D P H n := by
  rw [WordRun.frameFromView_eq40 D P H n (by omega), AspisRec40.Frames.frame_eq]
  change (firstCell ((AspisRows40.Protocol.protocol D).chain H (input P H).statement
    (effectiveProof D (input P H).stored H (input P H).statement (input P H).proof) n)).getD [] = _
  rw [← chain_effective, chain_first33 D _ _ H _ _ n hn]
  unfold AspisRR.RoundKS115.frame
  rw [AspisRR.RoundKS71R33.frame_eq40 separatedNode D P H n (by omega)]
  rfl

theorem commitment_before_final (link : QueryBeforeRho)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (row n : Nat) (hrow : row < 31) (hlo : 33 ≤ n) (hhi : n < 40) :
    Before (eval H (HitMass.original D (decision separatedNode) (canon P))).1
      (AspisRR.RoundKS115.frame D (canon P) H row)
      (frameFromView D (WordRun.Run40 D (canon P) H) n) := by
  have early := AspisRR.RoundKS115.rows_before D (canon P) H iv Q accepted budget clean
    row 31 hrow (by omega)
  have middle := link D (canon P) H iv Q accepted budget clean
  have late := AspisRR.RoundKSH3.accepted_final_order D P H iv Q accepted budget clean collision
    32 n (by omega) (by omega) hhi
  rw [← WordRun.frameFromView_eq40 D (canon P) H 32 (by omega),
    ← WordRun.frameFromView_eq40 D (canon P) H n (by omega),
    effective_frame_early D (canon P) H 32 (by omega)] at late
  exact before_trans _ (before_trans _ early middle) late

/-- All three entire word functions agree, not only their selected evaluations. -/
theorem accepted_final_choose (link : QueryBeforeRho)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n a, 33 ≤ n → n < 40 →
    firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
    AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a)
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n))
      (LiteralTranscript.erase (effectiveMessage D i.stored H i.statement i.proof n)) = w := by
  dsimp only
  intro n a hlo hhi hfirst
  rw [AspisR33.FinalDecoding.chain_enriched] at hfirst
  have aframe := AspisRR.RoundKS108.actual_frame_eq_decoder_view D (canon P) H n hhi a hfirst
  have shape := AspisRR.RoundKSH3.accepted_final_shape D P H iv Q accepted budget clean collision
  dsimp only at shape
  obtain ⟨valid,r0,w0,b2,w2,r2,b30,w30,v30,h0,h2,h30,hp2,hp30⟩ := shape.2.1
  let i := input (canon P) H
  let pf := effectiveProof D i.stored H i.statement i.proof
  have e0 : pf 0 = .initial r0 w0 := by rw [effectiveProof_off33 D _ H _ _ 0 (by omega)]; exact h0
  have e2 : pf 2 = .c2 b2 w2 := by rw [effectiveProof_off33 D _ H _ _ 2 (by omega)]; exact h2
  have e30 : pf 30 = .second b30 w30 := by rw [effectiveProof_off33 D _ H _ _ 30 (by omega)]; exact h30
  let tr := (eval H (HitMass.original D (decision separatedNode) (canon P))).1
  let f := AspisRR.RoundKS115.frame D (canon P) H
  have frameEq (j : Nat) (hj : j < 33) :
      f j = RawCutWordsFromView.frame D H i.statement pf j := by
    rw [← effective_frame_early D (canon P) H j hj,
      WordRun.frameFromView_eq40 D (canon P) H j (by omega)]
  have pred0 : AspisRR.RoundKS60.nodeCTarget 2 (f 0) = some r0 := by
    rw [frameEq 0 (by omega)]
    exact RWireConstructedWords.initial_root D H i.statement pf r0 w0 e0
  have pred2 : AspisRR.RoundKS60.nodeCTarget 2 (f 2) = some r2 := by
    rw [frameEq 2 (by omega)]
    exact RWireConstructedWords.c2_root D H i.statement pf b2 w2 r2 e2 hp2
  have pred30 : AspisRR.RoundKS60.nodeCTarget 3 (f 30) = some v30.1 := by
    rw [frameEq 30 (by omega)]
    exact RWireConstructedWords.second_root D H i.statement pf b30 w30 v30 e30 hp30
  have rec (j : Fin 5) (row : Nat) (hr : row < 31) (root : State)
      (pred : AspisRR.RoundKS60.nodeCTarget j (f row) = some root)
      (tag : BinMerkle32Path.Byte) (width : Nat) (idx : Nat) :
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node (tableBefore emptyTable tr a)
        tag width (BinMultiproof.slots 18 idx) root =
      BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
        (BinRawByteCutRecovery.cut tr (f row)))
        (BinMerkleRecordedLog.leaves tag width (BinRawByteCutRecovery.cut tr (f row)))
        (BinMultiproof.slots 18 idx) root := by
    have ord := commitment_before_final link D P H iv Q accepted budget clean collision row n hr hlo hhi
    rw [aframe] at ord
    exact decoder_recovery_eq_commitment_cut iv Q H _ (FS.eval_consistent H _) budget clean collision
      (f row) a j root ord.1 pred (Nat.le_of_lt ord.2) tag width _
  unfold AspisRR.RoundKS95.choose
  rw [transcript_effective, AspisRows40.Protocol.transcript_eq, effectiveMessage_eq]
  rw [LiteralTableChoiceRun.c1_root D H i.statement pf n r0 w0 e0,
    LiteralTableChoiceRun.c2_root D H i.statement pf n (by omega) b2 w2 r2 e2 hp2,
    LiteralTableChoiceRun.final_root D H i.statement pf n (by omega) b30 w30 v30 e30 hp30]
  have root0 : RawCutWordsFromView.rootFrom 8 (f 0) = r0 := by
    simpa [RawCutWordsFromView.rootFrom, RawByteCollisionTargets.pred_tail,
      BinRawByteCollisionTargets.pred_tail, RawByteCollisionTargets.trailing,
      BinRawByteCollisionTargets.trailing, AspisRR.RoundKS60.nodeCTarget] using
      congrArg (fun x => x.getD default) pred0
  have root2 : RawCutWordsFromView.rootFrom 8 (f 2) = r2 := by
    simpa [RawCutWordsFromView.rootFrom, RawByteCollisionTargets.pred_tail,
      BinRawByteCollisionTargets.pred_tail, RawByteCollisionTargets.trailing,
      BinRawByteCollisionTargets.trailing, AspisRR.RoundKS60.nodeCTarget] using
      congrArg (fun x => x.getD default) pred2
  have root30 : RawCutWordsFromView.rootFrom 9 (f 30) = v30.1 := by
    simpa [RawCutWordsFromView.rootFrom, RawByteCollisionTargets.pred_middle,
      BinRawByteCollisionTargets.pred_middle, RawByteCollisionTargets.fixed,
      BinRawByteCollisionTargets.fixed, AspisRR.RoundKS60.nodeCTarget] using
      congrArg (fun x => x.getD default) pred30
  change AspisRR.RoundKS95.words _ _ _ _ _ _ _ = _
  unfold AspisRR.RoundKS95.words AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS79.cutMap
  change CanonicalCutEnrichedTranscript.wordsFromMaps _ _ _ =
    CanonicalCutEnrichedTranscript.wordsFromMaps
      (fun x => (_ : Option BinMerkleLeafRecovery.LeafData).map Prod.fst)
      (fun x => (_ : Option BinMerkleLeafRecovery.LeafData).map Prod.fst)
      (fun x => (_ : Option BinMerkleLeafRecovery.LeafData).map Prod.fst)
  dsimp only
  change CanonicalCutEnrichedTranscript.wordsFromMaps _ _ _ =
    CanonicalCutEnrichedTranscript.wordsFromMaps
      (fun x => (BinMerkleLeafRecovery.recover _ _ (BinMultiproof.slots 18 x.val)
        (RawCutWordsFromView.rootFrom 8 (f 0))).map Prod.fst)
      (fun x => (BinMerkleLeafRecovery.recover _ _ (BinMultiproof.slots 18 x.val)
        (RawCutWordsFromView.rootFrom 8 (f 2))).map Prod.fst)
      (fun x => (BinMerkleLeafRecovery.recover _ _ (BinMultiproof.slots 18 x.val)
        (RawCutWordsFromView.rootFrom 9 (f 30))).map Prod.fst)
  rw [root0,root2,root30]
  congr 1
  · funext x; exact congrArg (fun z => z.map Prod.fst) (rec 2 0 (by omega) r0 pred0 0x71 480 x.val)
  · funext x; exact congrArg (fun z => z.map Prod.fst) (rec 2 2 (by omega) r2 pred2 0xf1 128 x.val)
  · funext x; exact congrArg (fun z => z.map Prod.fst) (rec 3 30 (by omega) v30.1 pred30 0x72 128 x.val)

#print axioms commitment_before_final
#print axioms accepted_final_choose
end AspisRR.RoundKSH4
end
