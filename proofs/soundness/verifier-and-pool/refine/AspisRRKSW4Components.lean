import AspisRRKSW4Stability
import AspisRRKSW3Syntax
import AspisRRKS115Commit
import RWireConstructedWords
import LiteralTableChoiceRun
import LiteralWordAgreement

/-! Full word components restored by the nodeC chooser through row 31. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSW4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open CanonicalCutEnrichedTranscript LiteralDecoderEnrichment
attribute [local irreducible] HitMass.original AspisRR.RoundKS14.decision

 theorem nodeC_components_through31 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) (n : Nat) (bound : n ≤ 31) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let a := RawCutWordsFromView.frameFromView D (view run) n
    let selected := AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a)
      (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H i.statement i.proof n))
      (LiteralTranscript.erase (i.proof n))
    let W := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    selected.c1 = W.c1 ∧ (2 ≤ n → selected.c2 = W.c2) ∧ (30 ≤ n → selected.final = W.final) := by
  dsimp only
  let C := canon P
  let i := input C H
  let run := eval H (HitMass.original D (decision separatedNode) C)
  let frame := fun k => RawCutWordsFromView.frameFromView D (view run) k
  let Pn := LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H i.statement i.proof n)
  let mn := LiteralTranscript.erase (i.proof n)
  let T := tableBefore emptyTable run.1 (frame n)
  obtain ⟨_, _, _, format⟩ := AspisRR.RoundKSW3.accepted_format_tag_late D P H iv Q
    accepted budget clean collision
  obtain ⟨_, r0, w0, b2, w2, r2, b30, w30, v30, h0, h2, h30, hp2, hp30⟩ := format
  have feq (k : Nat) (hk : k ≤ 33) : frame k = RawCutWordsFromView.frame D H i.statement i.proof k :=
    AspisRR.RoundKS71R33.frame_eq40 separatedNode D C H k hk
  have target0 : AspisRR.RoundKS60.nodeCTarget 2 (frame 0) = some r0 := by
    change BinRawByteCollisionTargets.pred 2 (frame 0) = _
    rw [feq 0 (by omega)]
    exact RWireConstructedWords.initial_root D H i.statement i.proof r0 w0 h0
  have target2 : AspisRR.RoundKS60.nodeCTarget 2 (frame 2) = some r2 := by
    change BinRawByteCollisionTargets.pred 2 (frame 2) = _
    rw [feq 2 (by omega)]
    exact RWireConstructedWords.c2_root D H i.statement i.proof b2 w2 r2 h2 hp2
  have target30 : AspisRR.RoundKS60.nodeCTarget 3 (frame 30) = some v30.1 := by
    change BinRawByteCollisionTargets.pred 3 (frame 30) = _
    rw [feq 30 (by omega)]
    exact RWireConstructedWords.second_root D H i.statement i.proof b30 w30 v30 h30 hp30
  have order (k : Nat) (hk : k ≤ n) : firstIdx (frame k) run.1 ≤ firstIdx (frame n) run.1 := by
    by_cases eq : k = n
    · rw [eq]
    · exact Nat.le_of_lt (AspisRR.RoundKS115.rows_before D C H iv Q accepted budget clean
        k n (by omega) bound).2
  have mapEq (k : Nat) (hk : k ≤ n) (j : Fin 5) (r : State)
      (target : AspisRR.RoundKS60.nodeCTarget j (frame k) = some r)
      (tag : BinMerkle32Path.Byte) (width : Nat) (index : Nat) :
      (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node T
        tag width (BinMultiproof.slots 18 index) r).map Prod.fst =
      AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node tag width run.1 (frame k) r index := by
    have he := nodeC_decoder_cut_stable iv Q H run (FS.eval_consistent H _) budget clean collision
      tag width (BinMultiproof.slots 18 index) r (frame k) (frame n) (order k hk) j
      (AspisRR.RoundKS71R33.frame_read40 separatedNode D C H k (by omega)) target
    exact congrArg (fun x => x.map Prod.fst) he
  have root0 : RawCutWordsFromView.rootFrom 8 (frame 0) = r0 := by
    change BinRawByteCollisionTargets.pred 2 (frame 0) = some r0 at target0
    simpa only [RawCutWordsFromView.rootFrom, RawByteCollisionTargets.pred_tail,
      BinRawByteCollisionTargets.pred_tail, RawByteCollisionTargets.trailing,
      BinRawByteCollisionTargets.trailing, Option.getD_some] using congrArg (fun x => x.getD default) target0
  have root2 : RawCutWordsFromView.rootFrom 8 (frame 2) = r2 := by
    change BinRawByteCollisionTargets.pred 2 (frame 2) = some r2 at target2
    simpa only [RawCutWordsFromView.rootFrom, RawByteCollisionTargets.pred_tail,
      BinRawByteCollisionTargets.pred_tail, RawByteCollisionTargets.trailing,
      BinRawByteCollisionTargets.trailing, Option.getD_some] using congrArg (fun x => x.getD default) target2
  have root30 : RawCutWordsFromView.rootFrom 9 (frame 30) = v30.1 := by
    change BinRawByteCollisionTargets.pred 3 (frame 30) = some v30.1 at target30
    simpa only [RawCutWordsFromView.rootFrom, RawByteCollisionTargets.pred_middle,
      BinRawByteCollisionTargets.pred_middle, RawByteCollisionTargets.fixed,
      BinRawByteCollisionTargets.fixed, Option.getD_some] using congrArg (fun x => x.getD default) target30
  have choice0 : LiteralTableWordChoice.c1Root Pn mn = r0 :=
    LiteralTableChoiceRun.c1_root D H i.statement i.proof n r0 w0 h0
  refine ⟨?_, ?_, ?_⟩
  · change TypedRecoveredWords.c1Value (fun j => (AspisRR.RoundKS95.recoverFromTable
        AspisRR.RoundKS23.node T 0x71 480 (BinMultiproof.slots 18 j.val)
        (LiteralTableWordChoice.c1Root Pn mn)).map Prod.fst) =
      TypedRecoveredWords.c1Value (fun j => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node
        0x71 480 run.1 (frame 0) (RawCutWordsFromView.rootFrom 8 (frame 0)) j.val)
    rw [choice0, root0]
    apply congrArg TypedRecoveredWords.c1Value
    funext j
    exact mapEq 0 (by omega) 2 r0 target0 0x71 480 j.val
  · intro hn2
    have choice2 := LiteralTableChoiceRun.c2_root D H i.statement i.proof n hn2 b2 w2 r2 h2 hp2
    change TypedRecoveredWords.c2Value (fun j => (AspisRR.RoundKS95.recoverFromTable
        AspisRR.RoundKS23.node T 0xf1 128 (BinMultiproof.slots 18 j.val)
        (LiteralTableWordChoice.c2Root Pn mn)).map Prod.fst) =
      TypedRecoveredWords.c2Value (fun j => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node
        0xf1 128 run.1 (frame 2) (RawCutWordsFromView.rootFrom 8 (frame 2)) j.val)
    change LiteralTableWordChoice.c2Root Pn mn = r2 at choice2
    rw [choice2, root2]
    apply congrArg TypedRecoveredWords.c2Value
    funext j
    exact mapEq 2 hn2 2 r2 target2 0xf1 128 j.val
  · intro hn30
    have choice30 := LiteralTableChoiceRun.final_root D H i.statement i.proof n hn30 b30 w30 v30 h30 hp30
    change (fun q => FoldedRecoveredWord.wordOfPacked
      ((AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node T 0x72 128
        (BinMultiproof.slots 18 (MerkleIndexGeometry.foldedIndex q).val)
        (LiteralTableWordChoice.finalRoot Pn mn)).map Prod.fst) q) =
      (fun q => FoldedRecoveredWord.wordOfPacked
        (AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node 0x72 128 run.1 (frame 30)
          (RawCutWordsFromView.rootFrom 9 (frame 30)) (MerkleIndexGeometry.foldedIndex q).val) q)
    change LiteralTableWordChoice.finalRoot Pn mn = v30.1 at choice30
    rw [choice30, root30]
    funext q
    rw [mapEq 30 hn30 3 v30.1 target30 0x72 128 (MerkleIndexGeometry.foldedIndex q).val]

theorem nodeC_restore_through31 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) (n : Nat) (bound : n ≤ 31) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let a := RawCutWordsFromView.frameFromView D (view run) n
    let W := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    let T := (LiteralByteProtocol.protocol D).transcript H i.statement i.proof n
    RawLiteralDecoderDensity.restore
      (AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a))
      (LiteralTranscript.erasePrefix T, LiteralTranscript.erase (i.proof n),
        (LiteralByteProtocol.protocol D).chal H i.statement i.proof n) =
      (enrichPrefix W T, enrichMessage W (i.proof n),
        (LiteralByteProtocol.protocol D).chal H i.statement i.proof n) := by
  have hc := nodeC_components_through31 D P H iv Q accepted budget clean collision n bound
  dsimp only at hc ⊢
  unfold RawLiteralDecoderDensity.restore
  dsimp only
  rw [LiteralTranscript.erasePrefix_round, FS2.transcript_round]
  exact LiteralWordAgreement.actual_output D H _ _ _ _ n
    (fun j hj => AspisRR.RoundKS20.canonical_valid separatedNode D P H accepted j (by omega))
    hc.1 hc.2.1 hc.2.2

#print axioms nodeC_restore_through31
#print axioms nodeC_components_through31
end AspisRR.RoundKSW4
end
