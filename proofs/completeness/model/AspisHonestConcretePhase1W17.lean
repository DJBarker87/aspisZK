import AspisHonestConcreteCausalSpecW17

/-! W17, part 5c (2 December 2026):
Phase 1 causal reply & erased-event invariants for `wAttempt`. -/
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

/-! ### Phase 1 abstract causal spec (free of concrete `ContractMap`/`commitFullTreeProg`/`root0OfN`) -/

theorem stateOf_prefix1 (H : Bytes → State) (pub : LiteralTranscript.Public) (B : Step) :
    (chalAt [] H pub B 0).2 =
      UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix (prefixOf [] H pub B 1)) := rfl

theorem prefix1_eq (H : Bytes → State) (pub : LiteralTranscript.Public) (B : Step)
    (m0 : LiteralTranscript.Message) (hm0 : rowMsg [] B 0 (prefixOf [] H pub B 0) = m0) :
    (⟨pub, [(m0, chalAt [] H pub B 0)]⟩ : LiteralTranscript.Prefix) = prefixOf [] H pub B 1 := by
  rw [← hm0]; rfl

theorem prefix_succ_eq (H : Bytes → State) (pub : LiteralTranscript.Public) (B : Step) (n : Nat) :
    (prefixOf [] H pub B n).ext (rowMsg [] B n (prefixOf [] H pub B n)) (chalAt [] H pub B n) =
      prefixOf [] H pub B (n + 1) := rfl

theorem phase1_bind_eval
    (H : Bytes → State) (pub : AspisRR.Public)
    (p0 : Program Bytes State (State × List SEvent))
    (c1w : LiteralTranscript.C1Word)
    (sem0 : LiteralTranscript.Prefix → (i : Fin 25) → SemanticRecordCodec.RowPayload i)
    (r0 : State) (evs0 : List SEvent) (hp0 : (eval H p0).2 = (r0, evs0))
    (rep0 : LiteralTranscript.Challenge) (evsR0 : List SEvent)
    (hr0 : (eval H (row0Prog AspisRR.RoundKS23.node pub r0)).2 = (rep0, evsR0))
    (P1 : LiteralTranscript.Prefix) (hP1 : (⟨pub, [(.initial r0 c1w, rep0)]⟩ : LiteralTranscript.Prefix) = P1)
    {rp1 : SemanticRecordCodec.RowPayload ⟨1, by omega⟩} (hrp1 : sem0 P1 ⟨1, by omega⟩ = rp1)
    (m1 : LiteralTranscript.Message)
    (hm1 : HonestSemanticReader.message ⟨1, by omega⟩ rp1 r0 c1w (fun _ => fun _ => 0) = m1)
    (rep1 : LiteralTranscript.Challenge) (evsR1 : List SEvent)
    (hr1 : (eval H (plainSemRowProg AspisRR.RoundKS23.node pub rep0.2 1
      (SemanticRecordCodec.payloadTag rp1) (SemanticRecordCodec.payloadBytes rp1))).2 = (rep1, evsR1)) :
    (eval H (bind p0 fun t0 =>
      let r0' := t0.1
      bind (row0Prog AspisRR.RoundKS23.node pub r0') fun r0Res =>
        let P1' : LiteralTranscript.Prefix := ⟨pub, [(.initial r0' c1w, r0Res.1)]⟩
        let rp1' := sem0 P1' ⟨1, by omega⟩
        let dummyC2 : LiteralTranscript.C2Word := fun _ => fun _ => 0
        let m1' := HonestSemanticReader.message ⟨1, by omega⟩ rp1' r0' c1w dummyC2
        bind (plainSemRowProg AspisRR.RoundKS23.node pub r0Res.1.2 1
            (SemanticRecordCodec.payloadTag rp1') (SemanticRecordCodec.payloadBytes rp1')) fun r1Res =>
          Program.done (r0', P1'.ext m1' r1Res.1,
            PayloadW10.unlift (chalVal r0Res.1), PayloadW10.unlift (chalVal r1Res.1),
            t0.2 ++ r0Res.2 ++ r1Res.2))).2 =
      (r0, P1.ext m1 rep1, PayloadW10.unlift (chalVal rep0), PayloadW10.unlift (chalVal rep1),
        evs0 ++ evsR0 ++ evsR1) := by
  rw [eval_bind_snd H _ _ hp0, eval_bind_snd H _ _ hr0]
  dsimp only
  rw [hP1, hrp1, hm1, eval_bind_snd H _ _ hr1, eval_done_w17]

theorem phase1_spec_abstract
    (pub : AspisRR.Public) (H : Bytes → State)
    (c1w : LiteralTranscript.C1Word) (c1D : Nat → C1) (r0 : State)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (semRule sem0 : LiteralTranscript.Prefix → (i : Fin 25) → SemanticRecordCodec.RowPayload i)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (p0 : Program Bytes State (State × List SEvent))
    (hp0_root : (eval H p0).2.1 = r0)
    (h_noStart0 : findStartRoot ((eval H p0).2.2.flatMap SEvent.erase) = none)
    (h_findLeaf0 : ∀ pos < 2 ^ 18,
      findLeaf 0x71 pos ((eval H p0).2.2.flatMap SEvent.erase) = some (encodeC1 (c1D pos)))
    (h_findLeafOther0 : ∀ tag ≠ (0x71 : Fin 256), ∀ pos,
      findLeaf tag pos ((eval H p0).2.2.flatMap SEvent.erase) = none)
    (h_noRow0 : ∀ row, findRowBytes row ((eval H p0).2.2.flatMap SEvent.erase) = none)
    (h_reads0 : ∀ kv ∈ ((eval H p0).2.2.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv.2 = H kv.1)
    (B : Step) (hB : B = baseRuleCausal semRule r0 c1w c2Rule openRule vRule)
    (Pf : Nat → LiteralTranscript.Prefix) (hPf : Pf = prefixOf [] H pub B)
    (hsem1 : sem0 (Pf 1) ⟨1, by omega⟩ = semRule (Pf 1) ⟨1, by omega⟩)
    (p1Prog : Program Bytes State (State × LiteralTranscript.Prefix × QM31Exact × QM31Exact × List SEvent))
    (hp1Prog : p1Prog = bind p0 fun t0 =>
      let r0' := t0.1
      bind (row0Prog AspisRR.RoundKS23.node pub r0') fun r0Res =>
        let P1' : LiteralTranscript.Prefix := ⟨pub, [(.initial r0' c1w, r0Res.1)]⟩
        let rp1' := sem0 P1' ⟨1, by omega⟩
        let dummyC2 : LiteralTranscript.C2Word := fun _ => fun _ => 0
        let m1' := HonestSemanticReader.message ⟨1, by omega⟩ rp1' r0' c1w dummyC2
        bind (plainSemRowProg AspisRR.RoundKS23.node pub r0Res.1.2 1
            (SemanticRecordCodec.payloadTag rp1') (SemanticRecordCodec.payloadBytes rp1')) fun r1Res =>
          Program.done (r0', P1'.ext m1' r1Res.1,
            PayloadW10.unlift (chalVal r0Res.1), PayloadW10.unlift (chalVal r1Res.1),
            t0.2 ++ r0Res.2 ++ r1Res.2))
    (p1 : State × LiteralTranscript.Prefix × QM31Exact × QM31Exact × List SEvent)
    (hp1 : p1 = (eval H p1Prog).2)
    (evs1 : List PVSim.Round23.Event)
    (hevs1 : evs1 = p1.2.2.2.2.flatMap SEvent.erase) :
    p1.1 = r0 ∧
    p1.2.1 = Pf 2 ∧
    p1.2.2.1 = PayloadW10.unlift (chalVal (chalAt [] H pub B 0)) ∧
    p1.2.2.2.1 = PayloadW10.unlift (chalVal (chalAt [] H pub B 1)) ∧
    findStartRoot evs1 = some r0 ∧
    (∀ pos < 2 ^ 18, findLeaf 0x71 pos evs1 = some (encodeC1 (c1D pos))) ∧
    (∀ tag ≠ (0x71 : Fin 256), ∀ pos, findLeaf tag pos evs1 = none) ∧
    findRowBytes 1 evs1 = some (SemanticRecordCodec.encode (semRule (Pf 1) ⟨1, by omega⟩)) ∧
    (∀ row ≥ 2, findRowBytes row evs1 = none) ∧
    (∀ kv ∈ evs1.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1) ∧
    (∀ kv ∈ ((eval H p0).2.2.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv ∈ evs1.flatMap (eventReadsNode AspisRR.RoundKS23.node pub)) ∧
    (∀ H_ev, (∀ kv ∈ evs1.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), H_ev kv.1 = H kv.1) →
      ∀ i < 2,
        (eval H (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2 =
        (eval H_ev (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2) := by
  subst hB; subst hPf; subst hp1; subst hevs1
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  set Pf := prefixOf [] H pub B
  set p1 := (eval H p1Prog).2
  set evs1 := p1.2.2.2.2.flatMap SEvent.erase
  have hmsg0 : rowMsg [] B 0 (Pf 0) = .initial r0 c1w := by
    simp [rowMsg, B, baseRuleCausal, HonestSemanticReader.rowMessage, HonestSemanticReader.message]
  have hrep0 : (eval H (row0Prog AspisRR.RoundKS23.node pub r0)).2.1 = chalAt [] H pub B 0 := by
    have h := row0Prog_reply_eq AspisRR.RoundKS23.node pub H r0 c1w
    rw [chalAt, msgAt, hmsg0, show prefixOf [] H pub B 0 = ⟨pub, []⟩ from rfl]
    exact h
  have hP1' : (⟨pub, [(.initial r0 c1w, chalAt [] H pub B 0)]⟩ : LiteralTranscript.Prefix) = Pf 1 :=
    prefix1_eq H pub B (.initial r0 c1w) hmsg0
  have hP2 : (Pf 1).ext (rowMsg [] B 1 (Pf 1)) (chalAt [] H pub B 1) = Pf 2 :=
    prefix_succ_eq H pub B 1
  have hm1_eq : HonestSemanticReader.message ⟨1, by omega⟩ (semRule (Pf 1) ⟨1, by omega⟩) r0 c1w
      (fun _ => fun _ => 0) = rowMsg [] B 1 (Pf 1) := by
    simp [rowMsg, B, baseRuleCausal, HonestSemanticReader.rowMessage, HonestSemanticReader.message]
  have hst1 : (chalAt [] H pub B 0).2 =
      UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 1)) :=
    stateOf_prefix1 H pub B
  have hrep1 : (eval H (plainSemRowProg AspisRR.RoundKS23.node pub (chalAt [] H pub B 0).2 1
      (SemanticRecordCodec.payloadTag (semRule (Pf 1) ⟨1, by omega⟩))
      (SemanticRecordCodec.payloadBytes (semRule (Pf 1) ⟨1, by omega⟩)))).2.1 =
      chalAt [] H pub B 1 := by
    rw [hst1]
    have h := plainSemRowProg_reply_eq AspisRR.RoundKS23.node pub H (Pf 1) (prefix_statement [] H pub B 1)
      1 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 1 (Pf 1))
      (HonestSemanticReader.rowBytes ⟨1, by omega⟩ (semRule (Pf 1) ⟨1, by omega⟩))
      (by rw [← hm1_eq]; rfl) _ _ (semRow_frame_bytes ⟨1, by omega⟩ _)
    rw [chalAt, msgAt]
    exact h
  have hp1_eq : p1 = (r0, Pf 2,
      PayloadW10.unlift (chalVal (chalAt [] H pub B 0)),
      PayloadW10.unlift (chalVal (chalAt [] H pub B 1)),
      (eval H p0).2.2 ++
      (eval H (row0Prog AspisRR.RoundKS23.node pub r0)).2.2 ++
      (eval H (plainSemRowProg AspisRR.RoundKS23.node pub (chalAt [] H pub B 0).2 1
        (SemanticRecordCodec.payloadTag (semRule (Pf 1) ⟨1, by omega⟩))
        (SemanticRecordCodec.payloadBytes (semRule (Pf 1) ⟨1, by omega⟩)))).2.2) := by
    have hsem1' : sem0 (Pf 1) ⟨1, by omega⟩ = semRule (Pf 1) ⟨1, by omega⟩ := hsem1
    have hp0_pair : (eval H p0).2 = (r0, (eval H p0).2.2) := Prod.ext hp0_root rfl
    have hr0_pair : (eval H (row0Prog AspisRR.RoundKS23.node pub r0)).2 =
        (chalAt [] H pub B 0, (eval H (row0Prog AspisRR.RoundKS23.node pub r0)).2.2) := Prod.ext hrep0 rfl
    have hr1_pair : (eval H (plainSemRowProg AspisRR.RoundKS23.node pub (chalAt [] H pub B 0).2 1
        (SemanticRecordCodec.payloadTag (semRule (Pf 1) ⟨1, by omega⟩))
        (SemanticRecordCodec.payloadBytes (semRule (Pf 1) ⟨1, by omega⟩)))).2 =
        (chalAt [] H pub B 1, (eval H (plainSemRowProg AspisRR.RoundKS23.node pub (chalAt [] H pub B 0).2 1
          (SemanticRecordCodec.payloadTag (semRule (Pf 1) ⟨1, by omega⟩))
          (SemanticRecordCodec.payloadBytes (semRule (Pf 1) ⟨1, by omega⟩)))).2.2) := Prod.ext hrep1 rfl
    have hres := phase1_bind_eval H pub p0 c1w sem0
      r0 (eval H p0).2.2 hp0_pair
      (chalAt [] H pub B 0) (eval H (row0Prog AspisRR.RoundKS23.node pub r0)).2.2 hr0_pair
      (Pf 1) hP1' hsem1'
      (rowMsg [] B 1 (Pf 1)) hm1_eq
      (chalAt [] H pub B 1)
      (eval H (plainSemRowProg AspisRR.RoundKS23.node pub (chalAt [] H pub B 0).2 1
        (SemanticRecordCodec.payloadTag (semRule (Pf 1) ⟨1, by omega⟩))
        (SemanticRecordCodec.payloadBytes (semRule (Pf 1) ⟨1, by omega⟩)))).2.2
      hr1_pair
    dsimp only [p1]
    rw [hp1Prog, hres, hP2]
  have hevs1_eq : evs1 =
      (eval H p0).2.2.flatMap SEvent.erase ++
      (eval H (row0Prog AspisRR.RoundKS23.node pub r0)).2.2.flatMap SEvent.erase ++
      (eval H (plainSemRowProg AspisRR.RoundKS23.node pub (chalAt [] H pub B 0).2 1
        (SemanticRecordCodec.payloadTag (semRule (Pf 1) ⟨1, by omega⟩))
        (SemanticRecordCodec.payloadBytes (semRule (Pf 1) ⟨1, by omega⟩)))).2.2.flatMap SEvent.erase := by
    dsimp only [evs1]
    rw [hp1_eq]
    simp only [List.flatMap_append]
  refine ⟨by rw [hp1_eq], by rw [hp1_eq], by rw [hp1_eq], by rw [hp1_eq], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hevs1_eq]
    apply findStartRoot_append_some
    rw [findStartRoot_append_none _ _ h_noStart0]
    simp [row0Prog, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findStartRoot]
  · intro pos hpos
    rw [hevs1_eq]
    exact findLeaf_append_left _ _ _ _ (findLeaf_append_left _ _ _ _ (h_findLeaf0 pos hpos))
  · intro tag hne pos
    rw [hevs1_eq]
    rw [findLeaf_append_right _ _ _ _ (by
      rw [findLeaf_append_right _ _ _ _ (h_findLeafOther0 tag hne pos)]
      simp [row0Prog, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findLeaf])]
    simp [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findLeaf]
  · rw [hevs1_eq]
    rw [findRowBytes_append_none' _ _ _ (by
      rw [findRowBytes_append_none' _ _ _ (h_noRow0 1)]
      simp [row0Prog, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
    simp only [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, findRowBytes, ↓reduceIte]
    exact congrArg some (semRow_frame_bytes ⟨1, by omega⟩ _)
  · intro row hrow
    rw [hevs1_eq]
    rw [findRowBytes_append_none' _ _ _ (by
      rw [findRowBytes_append_none' _ _ _ (h_noRow0 row)]
      simp [row0Prog, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes,
        show (0 : Nat) ≠ row by omega])]
    simp [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes,
      show (1 : Nat) ≠ row by omega]
  · rw [hevs1_eq]
    intro kv hkv
    simp only [List.flatMap_append, List.mem_append] at hkv
    rcases hkv with (hkv | hkv) | hkv
    · exact h_reads0 kv hkv
    · simp only [row0Prog, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, SEvent.erase, eventReadsNode,
        List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl <;> rfl
    · simp only [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, SEvent.erase, eventReadsNode,
        List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> rfl
  · intro kv hkv
    rw [hevs1_eq]
    simp only [List.flatMap_append, List.mem_append]
    exact Or.inl (Or.inl hkv)
  · intro H_ev hag i hi
    have h0_eq : eval H_ev (row0Prog AspisRR.RoundKS23.node pub r0) =
        eval H (row0Prog AspisRR.RoundKS23.node pub r0) := by
      apply eval_congr_log H H_ev
      intro kv hkv
      apply hag kv
      rw [hevs1_eq]
      simp only [List.flatMap_append, List.mem_append]
      left; right
      simp only [row0Prog, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil, List.cons_append,
        List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase, eventReadsNode] at hkv ⊢
      exact hkv
    have h1_eq : eval H_ev (plainSemRowProg AspisRR.RoundKS23.node pub (chalAt [] H pub B 0).2 1
          (SemanticRecordCodec.payloadTag (semRule (Pf 1) ⟨1, by omega⟩))
          (SemanticRecordCodec.payloadBytes (semRule (Pf 1) ⟨1, by omega⟩))) =
        eval H (plainSemRowProg AspisRR.RoundKS23.node pub (chalAt [] H pub B 0).2 1
          (SemanticRecordCodec.payloadTag (semRule (Pf 1) ⟨1, by omega⟩))
          (SemanticRecordCodec.payloadBytes (semRule (Pf 1) ⟨1, by omega⟩))) := by
      apply eval_congr_log H H_ev
      intro kv hkv
      apply hag kv
      rw [hevs1_eq]
      simp only [List.flatMap_append, List.mem_append]
      right
      simp only [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil, List.cons_append,
        List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase, eventReadsNode] at hkv ⊢
      exact hkv
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · have hHev0 := row0Prog_reply_eq AspisRR.RoundKS23.node pub H_ev r0 c1w
      have hH0 := row0Prog_reply_eq AspisRR.RoundKS23.node pub H r0 c1w
      rw [hmsg0, show Pf 0 = ⟨pub, []⟩ from rfl, ← hHev0, ← hH0, h0_eq]
    · have hHev1 := plainSemRowProg_reply_eq AspisRR.RoundKS23.node pub H_ev (Pf 1) (prefix_statement [] H pub B 1)
        1 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 1 (Pf 1))
        (HonestSemanticReader.rowBytes ⟨1, by omega⟩ (semRule (Pf 1) ⟨1, by omega⟩))
        (by rw [← hm1_eq]; rfl) _ _ (semRow_frame_bytes ⟨1, by omega⟩ _)
      rw [← hHev1, ← hst1, h1_eq, hrep1, chalAt, msgAt]

theorem wAttemptPhase1_eq
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State) :
    wAttemptPhase1 pub k sw checks C gCol dCol reg sorted padQ salts =
      bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 0⟩ .C1 0x71
          (fun i => encodeC1 (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol)) i)) (salts 0)) fun t0 =>
        let r0' := t0.1
        bind (row0Prog AspisRR.RoundKS23.node pub r0') fun r0Res =>
          let P1' : LiteralTranscript.Prefix := ⟨pub, [(.initial r0' (rustC1Word (mBaseOf C) (m28Of dCol)), r0Res.1)]⟩
          let rp1' := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
            C gCol dCol reg sorted padQ checks 0 P1' ⟨1, by omega⟩
          let dummyC2 : LiteralTranscript.C2Word := fun _ => fun _ => 0
          let m1' := HonestSemanticReader.message ⟨1, by omega⟩ rp1' r0' (rustC1Word (mBaseOf C) (m28Of dCol)) dummyC2
          bind (plainSemRowProg AspisRR.RoundKS23.node pub r0Res.1.2 1
              (SemanticRecordCodec.payloadTag rp1') (SemanticRecordCodec.payloadBytes rp1')) fun r1Res =>
            Program.done (r0', P1'.ext m1' r1Res.1,
              PayloadW10.unlift (chalVal r0Res.1), PayloadW10.unlift (chalVal r1Res.1),
              t0.2 ++ r0Res.2 ++ r1Res.2) := rfl

theorem phase1_spec
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r1Fn : LiteralTranscript.Prefix → State)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord) :
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let c1D := HonestWordPacking.c1 c1w
    let r0 := root0OfN AspisRR.RoundKS23.node H c1D salts
    let c2Rule := c2RuleOfR gCol reg sorted padQ
    let semRule := fun P => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C gCol dCol reg sorted padQ checks (r1Fn P) P
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let p1 := (eval H (wAttemptPhase1 pub k sw checks C gCol dCol reg sorted padQ salts)).2
    let evs1 := p1.2.2.2.2.flatMap SEvent.erase
    p1.1 = r0 ∧
    p1.2.1 = Pf 2 ∧
    p1.2.2.1 = PayloadW10.unlift (chalVal (chalAt [] H pub B 0)) ∧
    p1.2.2.2.1 = PayloadW10.unlift (chalVal (chalAt [] H pub B 1)) ∧
    findStartRoot evs1 = some r0 ∧
    (∀ pos < 2 ^ 18, findLeaf 0x71 pos evs1 = some (encodeC1 (c1D pos))) ∧
    (∀ tag ≠ (0x71 : Fin 256), ∀ pos, findLeaf tag pos evs1 = none) ∧
    findRowBytes 1 evs1 = some (SemanticRecordCodec.encode (semRule (Pf 1) ⟨1, by omega⟩)) ∧
    (∀ row ≥ 2, findRowBytes row evs1 = none) ∧
    (∀ kv ∈ evs1.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1) ∧
    (∀ kv ∈ ((eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 0⟩ .C1 0x71
        (fun i => encodeC1 (c1D i)) (salts 0))).2.2.flatMap SEvent.erase).flatMap
        (eventReadsNode AspisRR.RoundKS23.node pub),
      kv ∈ evs1.flatMap (eventReadsNode AspisRR.RoundKS23.node pub)) ∧
    (∀ H_ev, (∀ kv ∈ evs1.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), H_ev kv.1 = H kv.1) →
      ∀ i < 2,
        (eval H (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2 =
        (eval H_ev (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2) := by
  intro c1w c1D r0 c2Rule semRule B Pf p1 evs1
  have hp1Prog : wAttemptPhase1 pub k sw checks C gCol dCol reg sorted padQ salts =
      bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 0⟩ .C1 0x71 (fun i => encodeC1 (c1D i)) (salts 0)) fun t0 =>
        let r0' := t0.1
        bind (row0Prog AspisRR.RoundKS23.node pub r0') fun r0Res =>
          let P1' : LiteralTranscript.Prefix := ⟨pub, [(.initial r0' c1w, r0Res.1)]⟩
          let rp1' := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
            C gCol dCol reg sorted padQ checks 0 P1' ⟨1, by omega⟩
          let dummyC2 : LiteralTranscript.C2Word := fun _ => fun _ => 0
          let m1' := HonestSemanticReader.message ⟨1, by omega⟩ rp1' r0' c1w dummyC2
          bind (plainSemRowProg AspisRR.RoundKS23.node pub r0Res.1.2 1
              (SemanticRecordCodec.payloadTag rp1') (SemanticRecordCodec.payloadBytes rp1')) fun r1Res =>
            Program.done (r0', P1'.ext m1' r1Res.1,
              PayloadW10.unlift (chalVal r0Res.1), PayloadW10.unlift (chalVal r1Res.1),
              t0.2 ++ r0Res.2 ++ r1Res.2) := by
    refine (wAttemptPhase1_eq pub k sw checks C gCol dCol reg sorted padQ salts).trans ?_
    refine congrArg₂ AspisV8R19.OracleProgramOps.bind ?_ ?_
    · refine congrArg (fun fn => commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 0⟩ .C1 0x71 fn (salts 0)) ?_
      rfl
    · rfl
  exact phase1_spec_abstract pub H c1w c1D r0 c2Rule semRule
    (semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C gCol dCol reg sorted padQ checks 0)
    openRule vRule
    (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 0⟩ .C1 0x71 (fun i => encodeC1 (c1D i)) (salts 0))
    (commitFullTreeProg_root0 AspisRR.RoundKS23.node pub H k c1D salts)
    (commitFullTreeProg_no_start AspisRR.RoundKS23.node pub H ⟨k, 0⟩ .C1 0x71 (fun i => encodeC1 (c1D i)) (salts 0))
    (commitFullTreeProg_findLeaf AspisRR.RoundKS23.node pub H ⟨k, 0⟩ .C1 0x71 (fun i => encodeC1 (c1D i)) (salts 0))
    (fun tag hne pos => commitFullTreeProg_findLeaf_other AspisRR.RoundKS23.node pub H ⟨k, 0⟩ .C1 0x71 tag hne.symm
      (fun i => encodeC1 (c1D i)) (salts 0) pos)
    (commitFullTreeProg_no_row AspisRR.RoundKS23.node pub H ⟨k, 0⟩ .C1 0x71 (fun i => encodeC1 (c1D i)) (salts 0))
    (commitFullTreeProg_reads_sound AspisRR.RoundKS23.node pub H ⟨k, 0⟩ .C1 0x71 (fun i => encodeC1 (c1D i)) (salts 0))
    B rfl Pf rfl
    (semRuleOfRoot1_eq_at1 sw.pubR sw.sp sw.hsem sw.pc
      C gCol dCol reg sorted padQ checks 0 (r1Fn (Pf 1)) (Pf 1))
    (wAttemptPhase1 pub k sw checks C gCol dCol reg sorted padQ salts)
    hp1Prog p1 rfl evs1 rfl

end AspisRefine.HonestConcreteCompleteW17
