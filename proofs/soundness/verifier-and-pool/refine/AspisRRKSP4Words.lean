import AspisRRKSP4Later
import AspisRRKSP4Recovery
import AspisRRKSP3RowsShape

/-! Whole-word equality at both query-adjacent decoder tables. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSP4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open CanonicalCutEnrichedTranscript RawCutWordsFromView LiteralTableWordChoice
open AspisRR.RoundKS115 (frame)
attribute [local irreducible] HitMass.original AspisRR.RoundKS14.decision transcriptR33

theorem query_choose_eq (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (n : Nat) (lo : 31 ≤ n) (hi : n < 33) (a : Bytes)
    (first : firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement (input (canon P) H).proof n) = some a) :
    AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a
      (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 a)
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) (input (canon P) H).stored H
        (input (canon P) H).statement (input (canon P) H).proof n))
      (LiteralTranscript.erase ((input (canon P) H).proof n)) =
      AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))) := by
  let i := input (canon P) H
  let run := eval H (HitMass.original D (decision separatedNode) (canon P))
  let f := frame D (canon P) H
  obtain ⟨format,_,_,_,_⟩ := AspisRR.RoundKSP3.accepted_clean_shapes D P H iv Q ha budget bad coll
  obtain ⟨valid,r0,w0,b2,w2,r2,b30,w30,v30,h0,h2,h30,hp2,hp30⟩ := format
  have fe (c : Nat) (hc : c ≤ 33) : f c = RawCutWordsFromView.frame D H i.statement i.proof c :=
    AspisRR.RoundKS71R33.frame_eq40 separatedNode D (canon P) H c hc
  have root0 := RawCutConstructedWords.initial_root D H i.statement i.proof r0 w0 h0
  have root2 := RawCutConstructedWords.c2_root D H i.statement i.proof b2 w2 r2 h2 hp2
  have root30 := RawCutConstructedWords.second_root D H i.statement i.proof b30 w30 v30 h30 hp30
  have r0f : rootFrom 8 (f 0) = r0 := by
    unfold rootFrom
    rw [fe 0 (by omega), root0]
    rfl
  have r2f : rootFrom 8 (f 2) = r2 := by
    unfold rootFrom
    rw [fe 2 (by omega), root2]
    rfl
  have r30f : rootFrom 9 (f 30) = v30.1 := by
    unfold rootFrom
    rw [fe 30 (by omega), root30]
    rfl
  have target0 : AspisRR.RoundKS60.nodeCTarget 2 (f 0) = some r0 := by
    rw [fe 0 (by omega)]
    simpa only [AspisRR.RoundKS60.nodeCTarget, show (2 : Fin 5).val ≠ 0 by decide,
      show (2 : Fin 5).val ≠ 1 by decide, ite_false, BinRawByteCollisionTargets.pred_tail,
      RawByteCollisionTargets.pred_tail, BinRawByteCollisionTargets.trailing, RawByteCollisionTargets.trailing] using root0
  have target2 : AspisRR.RoundKS60.nodeCTarget 2 (f 2) = some r2 := by
    rw [fe 2 (by omega)]
    simpa only [AspisRR.RoundKS60.nodeCTarget, show (2 : Fin 5).val ≠ 0 by decide,
      show (2 : Fin 5).val ≠ 1 by decide, ite_false, BinRawByteCollisionTargets.pred_tail,
      RawByteCollisionTargets.pred_tail, BinRawByteCollisionTargets.trailing, RawByteCollisionTargets.trailing] using root2
  have target30 : AspisRR.RoundKS60.nodeCTarget 3 (f 30) = some v30.1 := by
    rw [fe 30 (by omega)]
    simpa only [AspisRR.RoundKS60.nodeCTarget, show (3 : Fin 5).val ≠ 0 by decide,
      show (3 : Fin 5).val ≠ 1 by decide, ite_false, BinRawByteCollisionTargets.pred_middle,
      RawByteCollisionTargets.pred_middle, BinRawByteCollisionTargets.fixed, RawByteCollisionTargets.fixed] using root30
  have order (c : Nat) (hc : c < 31) : firstIdx (f c) run.1 ≤ firstIdx a run.1 := by
    have before := AspisRR.RoundKS115.rows_before D (canon P) H iv Q ha budget bad c 31 hc (by omega)
    have ea := frame_eq_first D (canon P) H n hi a first
    by_cases eq : n = 31
    · subst n
      rw [ea] at before
      exact Nat.le_of_lt before.2
    · have eq : n = 32 := by omega
      subst n
      have last := row31_before32 D (canon P) H iv Q ha budget bad
      rw [ea] at last
      exact Nat.le_of_lt (lt_trans before.2 last.2)
  have read (c : Nat) (hc : c < 33) : Read run.1 (f c) :=
    AspisRR.RoundKS71R33.frame_read40 separatedNode D (canon P) H c hc
  have e0 (q : Fin 262144) := nodeC_table_later iv Q H run (FS.eval_consistent H _)
    budget bad coll (f 0) a (order 0 (by omega)) 2 r0 (read 0 (by omega)) target0
    0x71 480 (BinMultiproof.slots 18 q.val)
  have e2 (q : Fin 262144) := nodeC_table_later iv Q H run (FS.eval_consistent H _)
    budget bad coll (f 2) a (order 2 (by omega)) 2 r2 (read 2 (by omega)) target2
    0xf1 128 (BinMultiproof.slots 18 q.val)
  have e30 (q : Fin 65536) := nodeC_table_later iv Q H run (FS.eval_consistent H _)
    budget bad coll (f 30) a (order 30 (by omega)) 3 v30.1 (read 30 (by omega)) target30
    0x72 128 (BinMultiproof.slots 18 q.val)
  have preEq : transcriptR33 (pr D) i.stored H i.statement i.proof n =
      (LiteralByteProtocol.protocol D).transcript H i.statement i.proof n := by
    rw [transcript_first33 D (AspisRows40.Protocol.protocol D).extract _ H _ _ n (by omega),
      LiteralByteProtocol.transcript_eq, LiteralByteProtocol.transcript_eq]
  change AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a)
    (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n))
    (LiteralTranscript.erase (i.proof n)) = _
  unfold AspisRR.RoundKS95.choose
  rw [preEq, LiteralTableChoiceRun.c1_root D H i.statement i.proof n r0 w0 h0,
    LiteralTableChoiceRun.c2_root D H i.statement i.proof n (by omega) b2 w2 r2 h2 hp2,
    LiteralTableChoiceRun.final_root D H i.statement i.proof n (by omega) b30 w30 v30 h30 hp30]
  unfold AspisRR.RoundKS79.wordsFromRun
  change AspisRR.RoundKS95.words AspisRR.RoundKS23.node _ _ _ r0 r2 v30.1 =
    wordsFromMaps
      (fun q => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node 0x71 480 run.1 (f 0) (rootFrom 8 (f 0)) q.val)
      (fun q => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node 0xf1 128 run.1 (f 2) (rootFrom 8 (f 2)) q.val)
      (fun q => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node 0x72 128 run.1 (f 30) (rootFrom 9 (f 30)) q.val)
  rw [r0f,r2f,r30f]
  unfold AspisRR.RoundKS95.words AspisRR.RoundKS79.cutMap
  congr 1
  · funext q
    exact congrArg (Option.map Prod.fst) (e0 q)
  · funext q
    exact congrArg (Option.map Prod.fst) (e2 q)
  · funext q
    exact congrArg (Option.map Prod.fst) (e30 q)

#print axioms query_choose_eq
end AspisRR.RoundKSP4
end
