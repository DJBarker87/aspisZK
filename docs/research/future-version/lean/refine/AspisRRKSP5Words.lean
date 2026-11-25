import AspisRRKSP4Words

/-! Committed word components at every R1 decoder table. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSP5
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open CanonicalCutEnrichedTranscript RawCutWordsFromView LiteralTableWordChoice
open AspisRR.RoundKS115 (frame)
open AspisRR.RoundKSP4
attribute [local irreducible] HitMass.original AspisRR.RoundKS14.decision transcriptR33

theorem r1_choose_agrees (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (n : Nat) (hi : n < 33) (a : Bytes)
    (first : firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement (input (canon P) H).proof n) = some a) :
    let chosen := AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a
      (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 a)
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) (input (canon P) H).stored H
        (input (canon P) H).statement (input (canon P) H).proof n))
      (LiteralTranscript.erase ((input (canon P) H).proof n))
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P))))
    chosen.c1 = w.c1 ∧ (2 ≤ n → chosen.c2 = w.c2) ∧
      (30 ≤ n → chosen.final = w.final) := by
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
  have order (c : Nat) (hc : c ≤ n) (bound : c ≤ 31) :
      firstIdx (f c) run.1 ≤ firstIdx a run.1 := by
    have ea := frame_eq_first D (canon P) H n hi a first
    have eaF : f n = a := ea
    by_cases eq : c = n
    · subst c
      rw [eaF]
    · by_cases hn : n ≤ 31
      · have before := AspisRR.RoundKS115.rows_before D (canon P) H iv Q ha budget bad c n
          (by omega) hn
        rw [ea] at before
        exact Nat.le_of_lt before.2
      · have hn : n = 32 := by omega
        subst n
        have last := row31_before32 D (canon P) H iv Q ha budget bad
        rw [ea] at last
        by_cases h31 : c = 31
        · subst c
          exact Nat.le_of_lt last.2
        · have before := AspisRR.RoundKS115.rows_before D (canon P) H iv Q ha budget bad c 31
            (by omega) (by omega)
          exact Nat.le_of_lt (lt_trans before.2 last.2)
  have read (c : Nat) (hc : c < 33) : Read run.1 (f c) :=
    AspisRR.RoundKS71R33.frame_read40 separatedNode D (canon P) H c hc
  have e0 (q : Fin 262144) := nodeC_table_later iv Q H run (FS.eval_consistent H _)
    budget bad coll (f 0) a (order 0 (by omega) (by omega)) 2 r0 (read 0 (by omega)) target0
    0x71 480 (BinMultiproof.slots 18 q.val)
  have e2 (hn : 2 ≤ n) (q : Fin 262144) := nodeC_table_later iv Q H run (FS.eval_consistent H _)
    budget bad coll (f 2) a (order 2 hn (by omega)) 2 r2 (read 2 (by omega)) target2
    0xf1 128 (BinMultiproof.slots 18 q.val)
  have e30 (hn : 30 ≤ n) (q : Fin 65536) := nodeC_table_later iv Q H run (FS.eval_consistent H _)
    budget bad coll (f 30) a (order 30 hn (by omega)) 3 v30.1 (read 30 (by omega)) target30
    0x72 128 (BinMultiproof.slots 18 q.val)
  have preEq : transcriptR33 (pr D) i.stored H i.statement i.proof n =
      (LiteralByteProtocol.protocol D).transcript H i.statement i.proof n := by
    rw [transcript_first33 D (AspisRows40.Protocol.protocol D).extract _ H _ _ n (by omega),
      LiteralByteProtocol.transcript_eq, LiteralByteProtocol.transcript_eq]
  dsimp only
  have map0 :
      (fun q : Fin 262144 => (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable run.1 a) 0x71 480 (BinMultiproof.slots 18 q.val) r0).map Prod.fst) =
      (fun q : Fin 262144 => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node
        0x71 480 run.1 (f 0) r0 q.val) := by
    funext q
    exact congrArg (Option.map Prod.fst) (e0 q)
  have map2 (hn : 2 ≤ n) :
      (fun q : Fin 262144 => (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable run.1 a) 0xf1 128 (BinMultiproof.slots 18 q.val) r2).map Prod.fst) =
      (fun q : Fin 262144 => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node
        0xf1 128 run.1 (f 2) r2 q.val) := by
    funext q
    exact congrArg (Option.map Prod.fst) (e2 hn q)
  have map30 (hn : 30 ≤ n) :
      (fun q : Fin 65536 => (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable run.1 a) 0x72 128 (BinMultiproof.slots 18 q.val) v30.1).map Prod.fst) =
      (fun q : Fin 65536 => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node
        0x72 128 run.1 (f 30) v30.1 q.val) := by
    funext q
    exact congrArg (Option.map Prod.fst) (e30 hn q)
  refine ⟨?_, ?_, ?_⟩
  · unfold AspisRR.RoundKS95.choose
    rw [preEq, LiteralTableChoiceRun.c1_root D H i.statement i.proof n r0 w0 h0]
    unfold AspisRR.RoundKS95.words AspisRR.RoundKS79.wordsFromRun
    change (wordsFromMaps _ _ _).c1 = (wordsFromMaps
      (fun q => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node 0x71 480 run.1
        (f 0) (rootFrom 8 (f 0)) q.val) _ _).c1
    rw [r0f]
    change _ = _
    rw [← map0]
    rfl
  · intro hn
    unfold AspisRR.RoundKS95.choose
    rw [preEq, LiteralTableChoiceRun.c2_root D H i.statement i.proof n hn b2 w2 r2 h2 hp2]
    unfold AspisRR.RoundKS95.words AspisRR.RoundKS79.wordsFromRun
    change (wordsFromMaps _ _ _).c2 = (wordsFromMaps _
      (fun q => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node 0xf1 128 run.1
        (f 2) (rootFrom 8 (f 2)) q.val) _).c2
    rw [r2f]
    rw [← map2 hn]
    rfl
  · intro hn
    unfold AspisRR.RoundKS95.choose
    rw [preEq, LiteralTableChoiceRun.final_root D H i.statement i.proof n hn b30 w30 v30 h30 hp30]
    unfold AspisRR.RoundKS95.words AspisRR.RoundKS79.wordsFromRun
    change (wordsFromMaps _ _ _).final = (wordsFromMaps _ _
      (fun q => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node 0x72 128 run.1
        (f 30) (rootFrom 9 (f 30)) q.val)).final
    rw [r30f]
    rw [← map30 hn]
    rfl

#print axioms r1_choose_agrees
end AspisRR.RoundKSP5
end
