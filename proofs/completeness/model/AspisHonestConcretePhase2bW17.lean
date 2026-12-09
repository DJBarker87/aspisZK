import AspisHonestConcretePhase2aW17

/-! W17, part 5e (2 December 2026):
Phase 2b causal reply & erased-event invariants for `wAttempt` (Tree 2 + rows 30..31). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestConcreteCompleteW17
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortStoredExperimentC4
open AspisAcceptance (EW KQ natVec uvecg)
open PVSim.Round23.Provenance
open AspisRR.Repaired
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5
open HonestMerkleSlotW5 HonestMerkleWireW5 HonestFrontCausalW13
open AspisRefine.IdentifyW6 AspisRefine.ComposeW8 AspisRefine.NonVacuityW12
open AspisRefine.HonestOpeningClaims AspisRefine.HonestOpeningFolds
open AspisRefine.OpeningW10 AspisRefine.OpeningRustW12
open AspisRefine.HonestOpeningCausalW13
open AspisRefine.NodeMerkleW14
open AspisRefine.PublicWitnessW14
open AspisRefine.HonestOpeningCausalW14
open AspisRefine.HonestOpeningCausalW15
open AspisRefine.CompleteV2
open AspisRefine.HonestProviderW15
open AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestExplicitAcceptW17
open AspisRefine.HonestConcreteAttemptW17
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings
attribute [local instance] Classical.propDecidable

/-! ### Phase 2b abstract causal spec (Tree 2 + rows 30..31) -/

theorem phase2b_bind_eval
    (H : Bytes → State) (pub : AspisRR.Public)
    (vw : LiteralTranscript.VWord)
    (p2 : Program Bytes State (State × List SEvent))
    (openOfR2 : State → LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (P30 : LiteralTranscript.Prefix)
    (r2 : State) (evsT2 : List SEvent) (hp2 : (eval H p2).2 = (r2, evsT2))
    {r30} (hr30_eq : (openOfR2 r2 P30).row30 = r30)
    (rep30 : LiteralTranscript.Challenge) (evs30 : List SEvent)
    (h30 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P30))
      30 (OpeningRecordCodec.encodePayload .second r30))).2 = (rep30, evs30))
    (P31 : LiteralTranscript.Prefix) (hP31 : P30.ext (.second (OpeningRecordCodec.message r30) vw) rep30 = P31)
    {r31} (hr31_eq : (openOfR2 r2 P31).row31 = r31)
    (rep31 : LiteralTranscript.Challenge) (evs31 : List SEvent)
    (h31 : (eval H (queryRow31Prog AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P31))
      (OpeningRecordCodec.encodePayload .final r31))).2 = (rep31, evs31))
    (P32 : LiteralTranscript.Prefix) (hP32 : P31.ext (.payload (OpeningRecordCodec.message r31)) rep31 = P32) :
    (eval H (bind p2 fun t2 =>
      let r2' := t2.1
      let openR := openOfR2 r2'
      let r30' := (openR P30).row30
      bind (plainOpenRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P30))
          30 (OpeningRecordCodec.encodePayload .second r30')) fun res30 =>
        let P31' := P30.ext (.second (OpeningRecordCodec.message r30') vw) res30.1
        let r31' := (openR P31').row31
        bind (queryRow31Prog AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P31'))
            (OpeningRecordCodec.encodePayload .final r31')) fun res31 =>
          let P32' := P31'.ext (.payload (OpeningRecordCodec.message r31')) res31.1
          Program.done (r2', vw, P32', res31.1, t2.2 ++ res30.2 ++ res31.2))).2 =
      (r2, vw, P32, rep31, evsT2 ++ evs30 ++ evs31) := by
  rw [eval_bind_snd H _ _ hp2]; dsimp only
  rw [hr30_eq, eval_bind_snd H _ _ h30]; dsimp only
  rw [hP31, hr31_eq, eval_bind_snd H _ _ h31]; dsimp only
  rw [hP32, eval_done_w17]

theorem phase2b_spec_abstract
    (pub : AspisRR.Public) (H : Bytes → State)
    (r0 r2 : State) (c1w : LiteralTranscript.C1Word) (vw : LiteralTranscript.VWord)
    (vD : Nat → Folded)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → (i : Fin 25) → SemanticRecordCodec.RowPayload i)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (openOfR2 : State → LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (p2 : Program Bytes State (State × List SEvent))
    (hp2_root : (eval H p2).2.1 = r2)
    (h_findLeaf2 : ∀ pos < 2 ^ 18,
      findLeaf 0x72 pos ((eval H p2).2.2.flatMap SEvent.erase) = some (encodeFolded (vD pos)))
    (h_findLeafOther2 : ∀ tag ≠ (0x72 : Fin 256), ∀ pos,
      findLeaf tag pos ((eval H p2).2.2.flatMap SEvent.erase) = none)
    (h_noRow2 : ∀ row, findRowBytes row ((eval H p2).2.2.flatMap SEvent.erase) = none)
    (h_reads2 : ∀ kv ∈ ((eval H p2).2.2.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv.2 = H kv.1)
    (B : Step) (hB : B = baseRuleCausal semRule r0 c1w c2Rule openRule vRule)
    (Pf : Nat → LiteralTranscript.Prefix) (hPf : Pf = prefixOf [] H pub B)
    (hv30 : vRule (Pf 30) = vw)
    (hopen30 : (openOfR2 r2 (Pf 30)).row30 = (openRule (Pf 30)).row30)
    (hopen31 : (openOfR2 r2 (Pf 31)).row31 = (openRule (Pf 31)).row31)
    (p2bProg : Program Bytes State (State × LiteralTranscript.VWord × LiteralTranscript.Prefix × LiteralTranscript.Challenge × List SEvent))
    (hp2bProg : p2bProg = bind p2 fun t2 =>
      let r2' := t2.1
      let openR := openOfR2 r2'
      let r30' := (openR (Pf 30)).row30
      bind (plainOpenRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 30)))
          30 (OpeningRecordCodec.encodePayload .second r30')) fun res30 =>
        let P31' := (Pf 30).ext (.second (OpeningRecordCodec.message r30') vw) res30.1
        let r31' := (openR P31').row31
        bind (queryRow31Prog AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P31'))
            (OpeningRecordCodec.encodePayload .final r31')) fun res31 =>
          let P32' := P31'.ext (.payload (OpeningRecordCodec.message r31')) res31.1
          Program.done (r2', vw, P32', res31.1, t2.2 ++ res30.2 ++ res31.2))
    (p2b : State × LiteralTranscript.VWord × LiteralTranscript.Prefix × LiteralTranscript.Challenge × List SEvent)
    (hp2b : p2b = (eval H p2bProg).2)
    (evs2b : List PVSim.Round23.Event)
    (hevs2b : evs2b = p2b.2.2.2.2.flatMap SEvent.erase) :
    p2b.1 = r2 ∧
    p2b.2.1 = vw ∧
    p2b.2.2.1 = Pf 32 ∧
    p2b.2.2.2.1 = chalAt [] H pub B 31 ∧
    (∀ pos < 2 ^ 18, findLeaf 0x72 pos evs2b = some (encodeFolded (vD pos))) ∧
    (∀ tag ≠ (0x72 : Fin 256), ∀ pos, findLeaf tag pos evs2b = none) ∧
    findRowBytes 30 evs2b = some (OpeningRecordCodec.message (openRule (Pf 30)).row30) ∧
    findRowBytes 31 evs2b = some (OpeningRecordCodec.message (openRule (Pf 31)).row31) ∧
    (∀ row ≥ 32, findRowBytes row evs2b = none) ∧
    (∀ kv ∈ evs2b.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1) ∧
    (∀ kv ∈ ((eval H p2).2.2.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv ∈ evs2b.flatMap (eventReadsNode AspisRR.RoundKS23.node pub)) ∧
    (∀ H_ev, (∀ kv ∈ evs2b.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), H_ev kv.1 = H kv.1) →
      ∀ i, 30 ≤ i → i < 32 →
        (eval H (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2 =
        (eval H_ev (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2) := by
  subst hB; subst hPf; subst hp2b; subst hevs2b
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  set Pf := prefixOf [] H pub B
  set p2b := (eval H p2bProg).2
  set evs2b := p2b.2.2.2.2.flatMap SEvent.erase
  have hrep30 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 30)))
      30 (OpeningRecordCodec.encodePayload .second (openRule (Pf 30)).row30))).2.1 =
      chalAt [] H pub B 30 := by
    have h := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (Pf 30)
      30 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 30 (Pf 30))
      (OpeningRecordCodec.message (openRule (Pf 30)).row30)
      (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ (openRow_frame_bytes .second _)
    rw [chalAt, msgAt]; exact h
  have hP31 : (Pf 30).ext (.second (OpeningRecordCodec.message (openRule (Pf 30)).row30) vw)
      (chalAt [] H pub B 30) = Pf 31 := by
    have hm : rowMsg [] B 30 (Pf 30) = .second (OpeningRecordCodec.message (openRule (Pf 30)).row30) vw := by
      simp [rowMsg, B, baseRuleCausal, hv30]
    rw [← hm]; exact prefix_succ_eq H pub B 30
  have hrep31 : (eval H (queryRow31Prog AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 31)))
      (OpeningRecordCodec.encodePayload .final (openRule (Pf 31)).row31))).2.1 =
      chalAt [] H pub B 31 := by
    have h := queryRow31Prog_reply_eq AspisRR.RoundKS23.node pub H (Pf 31)
      (rowMsg [] B 31 (Pf 31)) (OpeningRecordCodec.message (openRule (Pf 31)).row31)
      (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ (openRow_frame_bytes .final _)
    rw [chalAt, msgAt]; exact h
  have hP32 : (Pf 31).ext (.payload (OpeningRecordCodec.message (openRule (Pf 31)).row31))
      (chalAt [] H pub B 31) = Pf 32 := by
    have hm : rowMsg [] B 31 (Pf 31) = .payload (OpeningRecordCodec.message (openRule (Pf 31)).row31) := by
      simp [rowMsg, B, baseRuleCausal]
    rw [← hm]; exact prefix_succ_eq H pub B 31
  have hp2b_eq : p2b = (r2, vw, Pf 32, chalAt [] H pub B 31,
      (eval H p2).2.2 ++
      (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 30)))
        30 (OpeningRecordCodec.encodePayload .second (openRule (Pf 30)).row30))).2.2 ++
      (eval H (queryRow31Prog AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 31)))
        (OpeningRecordCodec.encodePayload .final (openRule (Pf 31)).row31))).2.2) := by
    have hres := phase2b_bind_eval H pub vw p2 openOfR2 (Pf 30)
      r2 _ (prod_eq_of_fst _ _ hp2_root)
      hopen30 (chalAt [] H pub B 30) _ (prod_eq_of_fst _ _ hrep30)
      (Pf 31) hP31 hopen31 (chalAt [] H pub B 31) _ (prod_eq_of_fst _ _ hrep31)
      (Pf 32) hP32
    dsimp only [p2b]
    rw [hp2bProg, hres]
  have hevs2b_eq : evs2b =
      (eval H p2).2.2.flatMap SEvent.erase ++
      (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 30)))
        30 (OpeningRecordCodec.encodePayload .second (openRule (Pf 30)).row30))).2.2.flatMap SEvent.erase ++
      (eval H (queryRow31Prog AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 31)))
        (OpeningRecordCodec.encodePayload .final (openRule (Pf 31)).row31))).2.2.flatMap SEvent.erase := by
    dsimp only [evs2b]; rw [hp2b_eq]; simp only [List.flatMap_append]
  refine ⟨by rw [hp2b_eq], by rw [hp2b_eq], by rw [hp2b_eq], by rw [hp2b_eq], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pos hpos
    rw [hevs2b_eq]
    exact findLeaf_append_left _ _ _ _ (findLeaf_append_left _ _ _ _ (h_findLeaf2 pos hpos))
  · intro tag hne pos
    rw [hevs2b_eq]
    rw [findLeaf_append_right _ _ _ _ (by
      rw [findLeaf_append_right _ _ _ _ (h_findLeafOther2 tag hne pos)]
      simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findLeaf])]
    unfold queryRow31Prog
    simp only [eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.cons_append, List.nil_append, SEvent.erase, findLeaf]
    exact queryChainProg_findLeaf_none AspisRR.RoundKS23.node pub H tag pos 8 _ [] []
  · rw [hevs2b_eq]
    apply findRowBytes_append_some
    rw [findRowBytes_append_none' _ _ _ (h_noRow2 30)]
    simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, findRowBytes, ↓reduceIte]
    exact congrArg some (openRow_frame_bytes .second _)
  · rw [hevs2b_eq]
    rw [findRowBytes_append_none' _ _ _ (by
      rw [findRowBytes_append_none' _ _ _ (h_noRow2 31)]
      simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
    unfold queryRow31Prog
    simp only [eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.cons_append, List.nil_append,
      SEvent.erase, findRowBytes, ↓reduceIte]
    exact congrArg some (openRow_frame_bytes .final _)
  · intro row hrow
    rw [hevs2b_eq]
    rw [findRowBytes_append_none' _ _ _ (by
      rw [findRowBytes_append_none' _ _ _ (h_noRow2 row)]
      simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes, show (30 : Nat) ≠ row by omega])]
    unfold queryRow31Prog
    simp only [eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.cons_append, List.nil_append,
      SEvent.erase, findRowBytes, show (31 : Nat) ≠ row by omega, ↓reduceIte]
    exact queryChainProg_no_row AspisRR.RoundKS23.node pub H row 8 _ [] []
  · rw [hevs2b_eq]
    intro kv hkv
    simp only [List.flatMap_append, List.mem_append] at hkv
    rcases hkv with (hkv | hkv) | hkv
    · exact h_reads2 kv hkv
    · simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, SEvent.erase, eventReadsNode, List.mem_cons,
        List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> rfl
    · unfold queryRow31Prog at hkv
      simp only [eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.cons_append, List.nil_append,
        SEvent.erase, eventReadsNode, List.mem_cons] at hkv
      rcases hkv with rfl | ht
      · rfl
      · exact queryChainProg_reads_sound AspisRR.RoundKS23.node pub H 8 _ [] [] kv ht
  · intro kv hkv
    rw [hevs2b_eq]
    simp only [List.flatMap_append, List.mem_append]
    exact Or.inl (Or.inl hkv)
  · intro H_ev hag i hi30 hi32
    have hiCases : i = 30 ∨ i = 31 := by omega
    rcases hiCases with rfl | rfl
    · have hHev := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H_ev (Pf 30)
        30 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 30 (Pf 30))
        (OpeningRecordCodec.message (openRule (Pf 30)).row30)
        (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ (openRow_frame_bytes .second _)
      have hpeq : eval H_ev (plainOpenRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 30)))
          30 (OpeningRecordCodec.encodePayload .second (openRule (Pf 30)).row30)) =
          eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 30)))
          30 (OpeningRecordCodec.encodePayload .second (openRule (Pf 30)).row30)) := by
        apply eval_congr_log H H_ev; intro kv hkv; apply hag kv
        rw [hevs2b_eq]; simp only [List.flatMap_append, List.mem_append]
        left; right
        simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil, List.cons_append,
          List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase, eventReadsNode] at hkv ⊢
        exact hkv
      rw [← hHev, hpeq, hrep30, chalAt, msgAt]
    · have hHev := queryRow31Prog_reply_eq AspisRR.RoundKS23.node pub H_ev (Pf 31)
        (rowMsg [] B 31 (Pf 31)) (OpeningRecordCodec.message (openRule (Pf 31)).row31)
        (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ (openRow_frame_bytes .final _)
      have hpeq : eval H_ev (queryRow31Prog AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 31)))
          (OpeningRecordCodec.encodePayload .final (openRule (Pf 31)).row31)) =
          eval H (queryRow31Prog AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 31)))
          (OpeningRecordCodec.encodePayload .final (openRule (Pf 31)).row31)) := by
        apply eval_congr_log H H_ev; intro kv hkv; apply hag kv
        rw [hevs2b_eq]; simp only [List.flatMap_append, List.mem_append]
        right
        unfold queryRow31Prog at hkv ⊢
        simp only [eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil, List.cons_append,
          List.nil_append, List.flatMap_cons, SEvent.erase, eventReadsNode, List.mem_cons] at hkv ⊢
        rcases hkv with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr (queryChainProg_log_sub_reads AspisRR.RoundKS23.node pub H 8 _ [] [] kv ht)
      rw [← hHev, hpeq, hrep31, chalAt, msgAt]

theorem wAttemptPhase2b_eq
    (pub : AspisRR.Public) (k : Nat)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (P30 : LiteralTranscript.Prefix) :
    wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30 =
      bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 2⟩ .folded 0x72
          (fun i => encodeFolded (HonestFoldedPadded.foldedPadded (vRuleOfR C gCol dCol reg sorted padQ P30) i)) (salts 2)) fun t2 =>
        let r2' := t2.1
        let openR := openRuleOfRoot2 C gCol dCol reg sorted padQ r2'
        let r30' := (openR P30).row30
        bind (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P30))
            30 (OpeningRecordCodec.encodePayload .second r30')) fun res30 =>
          let P31' := P30.ext (.second (OpeningRecordCodec.message r30') (vRuleOfR C gCol dCol reg sorted padQ P30)) res30.1
          let r31' := (openR P31').row31
          bind (queryRow31Prog AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P31'))
              (OpeningRecordCodec.encodePayload .final r31')) fun res31 =>
            let P32' := P31'.ext (.payload (OpeningRecordCodec.message r31')) res31.1
            Program.done (r2', vRuleOfR C gCol dCol reg sorted padQ P30, P32', res31.1, t2.2 ++ res30.2 ++ res31.2) := rfl

theorem phase2b_spec
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (semRule : LiteralTranscript.Prefix → (i : Fin 25) → SemanticRecordCodec.RowPayload i)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word) :
    let vRule := vRuleOfR C gCol dCol reg sorted padQ
    let openRule := fun P => openRuleOfRoot2 C gCol dCol reg sorted padQ
      (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) salts) P
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let vw := vRule (Pf 30)
    let vD := HonestFoldedPadded.foldedPadded vw
    let r2 := root2OfN AspisRR.RoundKS23.node H vD salts
    let p2b := (eval H (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts (Pf 30))).2
    let evs2b := p2b.2.2.2.2.flatMap SEvent.erase
    p2b.1 = r2 ∧
    p2b.2.1 = vw ∧
    p2b.2.2.1 = Pf 32 ∧
    p2b.2.2.2.1 = chalAt [] H pub B 31 ∧
    (∀ pos < 2 ^ 18, findLeaf 0x72 pos evs2b = some (encodeFolded (vD pos))) ∧
    (∀ tag ≠ (0x72 : Fin 256), ∀ pos, findLeaf tag pos evs2b = none) ∧
    findRowBytes 30 evs2b = some (OpeningRecordCodec.message (openRule (Pf 30)).row30) ∧
    findRowBytes 31 evs2b = some (OpeningRecordCodec.message (openRule (Pf 31)).row31) ∧
    (∀ row ≥ 32, findRowBytes row evs2b = none) ∧
    (∀ kv ∈ evs2b.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1) ∧
    (∀ kv ∈ ((eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 2⟩ .folded 0x72
        (fun i => encodeFolded (vD i)) (salts 2))).2.2.flatMap SEvent.erase).flatMap
        (eventReadsNode AspisRR.RoundKS23.node pub),
      kv ∈ evs2b.flatMap (eventReadsNode AspisRR.RoundKS23.node pub)) ∧
    (∀ H_ev, (∀ kv ∈ evs2b.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), H_ev kv.1 = H kv.1) →
      ∀ i, 30 ≤ i → i < 32 →
        (eval H (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2 =
        (eval H_ev (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2) := by
  intro vRule openRule B Pf vw vD r2 p2b evs2b
  have hopen31 : (openRuleOfRoot2 C gCol dCol reg sorted padQ r2 (Pf 31)).row31 =
      (openRule (Pf 31)).row31 := by
    have hv31 : vRule (Pf 31) = vw := vRule_prefix_eq H pub B C gCol dCol reg sorted padQ 31 (by omega)
    change (openRuleOfRoot2 C gCol dCol reg sorted padQ r2 (Pf 31)).row31 =
      (openRuleOfRoot2 C gCol dCol reg sorted padQ
        (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule (Pf 31))) salts) (Pf 31)).row31
    rw [hv31]
  have hp2bProg : wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts (Pf 30) =
      bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 2⟩ .folded 0x72 (fun i => encodeFolded (vD i)) (salts 2)) fun t2 =>
        let r2' := t2.1
        let openR := openRuleOfRoot2 C gCol dCol reg sorted padQ r2'
        let r30' := (openR (Pf 30)).row30
        bind (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 30)))
            30 (OpeningRecordCodec.encodePayload .second r30')) fun res30 =>
          let P31' := (Pf 30).ext (.second (OpeningRecordCodec.message r30') vw) res30.1
          let r31' := (openR P31').row31
          bind (queryRow31Prog AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P31'))
              (OpeningRecordCodec.encodePayload .final r31')) fun res31 =>
            let P32' := P31'.ext (.payload (OpeningRecordCodec.message r31')) res31.1
            Program.done (r2', vw, P32', res31.1, t2.2 ++ res30.2 ++ res31.2) := by
    refine (wAttemptPhase2b_eq pub k C gCol dCol reg sorted padQ salts (Pf 30)).trans ?_
    refine congrArg₂ AspisV8R19.OracleProgramOps.bind ?_ ?_
    · refine congrArg (fun fn => commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 2⟩ .folded 0x72 fn (salts 2)) ?_
      rfl
    · rfl
  exact phase2b_spec_abstract pub H r0 r2 c1w vw vD c2Rule semRule openRule
    (openRuleOfRoot2 C gCol dCol reg sorted padQ) vRule
    (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 2⟩ .folded 0x72 (fun i => encodeFolded (vD i)) (salts 2))
    (commitFullTreeProg_root2 AspisRR.RoundKS23.node pub H k vD salts)
    (commitFullTreeProg_findLeaf AspisRR.RoundKS23.node pub H ⟨k, 2⟩ .folded 0x72 (fun i => encodeFolded (vD i)) (salts 2))
    (fun tag hne pos => commitFullTreeProg_findLeaf_other AspisRR.RoundKS23.node pub H ⟨k, 2⟩ .folded 0x72 tag hne.symm
      (fun i => encodeFolded (vD i)) (salts 2) pos)
    (commitFullTreeProg_no_row AspisRR.RoundKS23.node pub H ⟨k, 2⟩ .folded 0x72 (fun i => encodeFolded (vD i)) (salts 2))
    (commitFullTreeProg_reads_sound AspisRR.RoundKS23.node pub H ⟨k, 2⟩ .folded 0x72 (fun i => encodeFolded (vD i)) (salts 2))
    B rfl Pf rfl rfl rfl hopen31
    (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts (Pf 30))
    hp2bProg p2b rfl evs2b rfl

end AspisRefine.HonestConcreteCompleteW17
