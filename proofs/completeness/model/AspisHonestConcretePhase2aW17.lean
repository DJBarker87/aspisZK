import AspisHonestConcretePhase1W17

/-! W17, part 5d (2 December 2026):
Phase 2a causal reply & erased-event invariants for `wAttempt` (Tree 1 + rows 2..29). -/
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

/-! ### Phase 2a abstract causal spec (free of concrete `ContractMap`/`commitFullTreeProg`/`root1OfN`) -/

theorem prod_eq_of_fst {α β : Type} (p : α × β) (a : α) (h : p.1 = a) : p = (a, p.2) :=
  Prod.ext h rfl

theorem phase2a_bind_eval
    (H : Bytes → State) (pub : AspisRR.Public)
    (r0 : State) (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (p1 : Program Bytes State (State × List SEvent))
    (semOfR1 : State → LiteralTranscript.Prefix → (i : Fin 25) → SemanticRecordCodec.RowPayload i)
    (open0 : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (P2 : LiteralTranscript.Prefix)
    (r1 : State) (evsT1 : List SEvent) (hp1 : (eval H p1).2 = (r1, evsT1))
    (P25 : LiteralTranscript.Prefix) (evsSem : List SEvent)
    (hsem : (eval H (semRowsProg pub r0 c1w c2w (semOfR1 r1) 2 23 P2)).2 = (P25, evsSem))
    {r25} (hr25_eq : (open0 P25).row25 = r25)
    (rep25 : LiteralTranscript.Challenge) (evs25 : List SEvent)
    (h25 : (eval H (plainSemRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P25))
      25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow r25))).2 = (rep25, evs25))
    (P26 : LiteralTranscript.Prefix) (hP26 : P25.ext (.payload (CircleRecordCodec.message r25)) rep25 = P26)
    {r26} (hr26_eq : (open0 P26).row26 = r26)
    (rep26 : LiteralTranscript.Challenge) (evs26 : List SEvent)
    (h26 : (eval H (reseedSemRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P26))
      (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow r26))).2 = (rep26, evs26))
    (P27 : LiteralTranscript.Prefix) (hP27 : P26.ext (.payload (CircleRecordCodec.message r26)) rep26 = P27)
    {r27} (hr27_eq : (open0 P27).row27 = r27)
    (rep27 : LiteralTranscript.Challenge) (evs27 : List SEvent)
    (h27 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P27))
      27 (OpeningRecordCodec.encodePayload .gamma r27))).2 = (rep27, evs27))
    (P28 : LiteralTranscript.Prefix) (hP28 : P27.ext (.payload (OpeningRecordCodec.message r27)) rep27 = P28)
    {r28} (hr28_eq : (open0 P28).row28 = r28)
    (rep28 : LiteralTranscript.Challenge) (evs28 : List SEvent)
    (h28 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P28))
      28 (OpeningRecordCodec.encodePayload .kappa r28))).2 = (rep28, evs28))
    (P29 : LiteralTranscript.Prefix) (hP29 : P28.ext (.payload (OpeningRecordCodec.message r28)) rep28 = P29)
    {r29} (hr29_eq : (open0 P29).row29 = r29)
    (rep29 : LiteralTranscript.Challenge) (evs29 : List SEvent)
    (h29 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P29))
      29 (OpeningRecordCodec.encodePayload .first r29))).2 = (rep29, evs29))
    (P30 : LiteralTranscript.Prefix) (hP30 : P29.ext (.payload (OpeningRecordCodec.message r29)) rep29 = P30) :
    (eval H (bind p1 fun t1 =>
      let r1' := t1.1
      let semR := semOfR1 r1'
      bind (semRowsProg pub r0 c1w c2w semR 2 23 P2) fun semRes =>
        let P25' := semRes.1
        let r25' := (open0 P25').row25
        bind (plainSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P25'))
            25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow r25')) fun res25 =>
          let P26' := P25'.ext (.payload (CircleRecordCodec.message r25')) res25.1
          let r26' := (open0 P26').row26
          bind (reseedSemRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P26'))
              (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow r26')) fun res26 =>
            let P27' := P26'.ext (.payload (CircleRecordCodec.message r26')) res26.1
            let r27' := (open0 P27').row27
            bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P27'))
                27 (OpeningRecordCodec.encodePayload .gamma r27')) fun res27 =>
              let P28' := P27'.ext (.payload (OpeningRecordCodec.message r27')) res27.1
              let r28' := (open0 P28').row28
              bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                  (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P28'))
                  28 (OpeningRecordCodec.encodePayload .kappa r28')) fun res28 =>
                let P29' := P28'.ext (.payload (OpeningRecordCodec.message r28')) res28.1
                let r29' := (open0 P29').row29
                bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P29'))
                    29 (OpeningRecordCodec.encodePayload .first r29')) fun res29 =>
                  let P30' := P29'.ext (.payload (OpeningRecordCodec.message r29')) res29.1
                  Program.done (r1', c2w, P30',
                    t1.2 ++ semRes.2 ++ res25.2 ++ res26.2 ++ res27.2 ++ res28.2 ++ res29.2))).2 =
      (r1, c2w, P30, evsT1 ++ evsSem ++ evs25 ++ evs26 ++ evs27 ++ evs28 ++ evs29) := by
  rw [eval_bind_snd H _ _ hp1]; dsimp only
  rw [eval_bind_snd H _ _ hsem]; dsimp only
  rw [hr25_eq, eval_bind_snd H _ _ h25]; dsimp only
  rw [hP26, hr26_eq, eval_bind_snd H _ _ h26]; dsimp only
  rw [hP27, hr27_eq, eval_bind_snd H _ _ h27]; dsimp only
  rw [hP28, hr28_eq, eval_bind_snd H _ _ h28]; dsimp only
  rw [hP29, hr29_eq, eval_bind_snd H _ _ h29]; dsimp only
  rw [hP30, eval_done_w17]

theorem phase2a_spec_abstract
    (pub : AspisRR.Public) (H : Bytes → State)
    (r0 r1 : State) (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (c2D : Nat → C2)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → (i : Fin 25) → SemanticRecordCodec.RowPayload i)
    (semOfR1 : State → LiteralTranscript.Prefix → (i : Fin 25) → SemanticRecordCodec.RowPayload i)
    (openRule open0 : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (p1 : Program Bytes State (State × List SEvent))
    (hp1_root : (eval H p1).2.1 = r1)
    (h_findLeaf1 : ∀ pos < 2 ^ 18,
      findLeaf 0xf1 pos ((eval H p1).2.2.flatMap SEvent.erase) = some (encodeC2 (c2D pos)))
    (h_findLeafOther1 : ∀ tag ≠ (0xf1 : Fin 256), ∀ pos,
      findLeaf tag pos ((eval H p1).2.2.flatMap SEvent.erase) = none)
    (h_noRow1 : ∀ row, findRowBytes row ((eval H p1).2.2.flatMap SEvent.erase) = none)
    (h_reads1 : ∀ kv ∈ ((eval H p1).2.2.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv.2 = H kv.1)
    (B : Step) (hB : B = baseRuleCausal semRule r0 c1w c2Rule openRule vRule)
    (Pf : Nat → LiteralTranscript.Prefix) (hPf : Pf = prefixOf [] H pub B)
    (hsemR_eq : ∀ i (hi : i < 25), 2 ≤ i → semOfR1 r1 (Pf i) = semRule (Pf i))
    (hc2_eq : ∀ i, 2 ≤ i → c2Rule (Pf i) = c2w)
    (hopen25 : (open0 (Pf 25)).row25 = (openRule (Pf 25)).row25)
    (hopen26 : (open0 (Pf 26)).row26 = (openRule (Pf 26)).row26)
    (hopen27 : (open0 (Pf 27)).row27 = (openRule (Pf 27)).row27)
    (hopen28 : (open0 (Pf 28)).row28 = (openRule (Pf 28)).row28)
    (hopen29 : (open0 (Pf 29)).row29 = (openRule (Pf 29)).row29)
    (p2aProg : Program Bytes State (State × LiteralTranscript.C2Word × LiteralTranscript.Prefix × List SEvent))
    (hp2aProg : p2aProg = bind p1 fun t1 =>
      let r1' := t1.1
      let semR := semOfR1 r1'
      bind (semRowsProg pub r0 c1w c2w semR 2 23 (Pf 2)) fun semRes =>
        let P25' := semRes.1
        let r25' := (open0 P25').row25
        bind (plainSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P25'))
            25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow r25')) fun res25 =>
          let P26' := P25'.ext (.payload (CircleRecordCodec.message r25')) res25.1
          let r26' := (open0 P26').row26
          bind (reseedSemRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P26'))
              (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow r26')) fun res26 =>
            let P27' := P26'.ext (.payload (CircleRecordCodec.message r26')) res26.1
            let r27' := (open0 P27').row27
            bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P27'))
                27 (OpeningRecordCodec.encodePayload .gamma r27')) fun res27 =>
              let P28' := P27'.ext (.payload (OpeningRecordCodec.message r27')) res27.1
              let r28' := (open0 P28').row28
              bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                  (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P28'))
                  28 (OpeningRecordCodec.encodePayload .kappa r28')) fun res28 =>
                let P29' := P28'.ext (.payload (OpeningRecordCodec.message r28')) res28.1
                let r29' := (open0 P29').row29
                bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P29'))
                    29 (OpeningRecordCodec.encodePayload .first r29')) fun res29 =>
                  let P30' := P29'.ext (.payload (OpeningRecordCodec.message r29')) res29.1
                  Program.done (r1', c2w, P30',
                    t1.2 ++ semRes.2 ++ res25.2 ++ res26.2 ++ res27.2 ++ res28.2 ++ res29.2))
    (p2a : State × LiteralTranscript.C2Word × LiteralTranscript.Prefix × List SEvent)
    (hp2a : p2a = (eval H p2aProg).2)
    (evs2a : List PVSim.Round23.Event)
    (hevs2a : evs2a = p2a.2.2.2.flatMap SEvent.erase) :
    p2a.1 = r1 ∧
    p2a.2.1 = c2w ∧
    p2a.2.2.1 = Pf 30 ∧
    (∀ pos < 2 ^ 18, findLeaf 0xf1 pos evs2a = some (encodeC2 (c2D pos))) ∧
    (∀ tag ≠ (0xf1 : Fin 256), ∀ pos, findLeaf tag pos evs2a = none) ∧
    (∀ row (hrow : row < 25), 2 ≤ row →
      findRowBytes row evs2a = some (SemanticRecordCodec.encode (semRule (Pf row) ⟨row, hrow⟩))) ∧
    findRowBytes 25 evs2a = some (CircleRecordCodec.message (openRule (Pf 25)).row25) ∧
    findRowBytes 26 evs2a = some (CircleRecordCodec.message (openRule (Pf 26)).row26) ∧
    findRowBytes 27 evs2a = some (OpeningRecordCodec.message (openRule (Pf 27)).row27) ∧
    findRowBytes 28 evs2a = some (OpeningRecordCodec.message (openRule (Pf 28)).row28) ∧
    findRowBytes 29 evs2a = some (OpeningRecordCodec.message (openRule (Pf 29)).row29) ∧
    (∀ row ≥ 30, findRowBytes row evs2a = none) ∧
    (∀ kv ∈ evs2a.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1) ∧
    (∀ kv ∈ ((eval H p1).2.2.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv ∈ evs2a.flatMap (eventReadsNode AspisRR.RoundKS23.node pub)) ∧
    (∀ H_ev, (∀ kv ∈ evs2a.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), H_ev kv.1 = H kv.1) →
      ∀ i, 2 ≤ i → i < 30 →
        (eval H (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2 =
        (eval H_ev (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2) := by
  subst hB; subst hPf; subst hp2a; subst hevs2a
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  set Pf := prefixOf [] H pub B
  set p2a := (eval H p2aProg).2
  set evs2a := p2a.2.2.2.flatMap SEvent.erase
  let semR := semOfR1 r1
  have hB_sem : ∀ i (hi : i < 25), 2 ≤ i →
      B i (Pf i) = HonestSemanticReader.message ⟨i, hi⟩ (semR (Pf i) ⟨i, hi⟩) r0 c1w c2w := by
    intro i hi h2
    simp only [B, baseRuleCausal, dite_eq_left hi, HonestSemanticReader.rowMessage,
      hsemR_eq i hi h2, hc2_eq i h2, semR]
  have hP25 := semRowsProg_prefix_eq pub H r0 c1w c2w semR B hB_sem 2 23 (by omega) (by omega)
  rw [show prefixOf [] H pub B 2 = Pf 2 from rfl, show prefixOf [] H pub B (2 + 23) = Pf 25 from rfl,
    show semR = semOfR1 r1 from rfl] at hP25
  have hsem_hit := fun row (hrow : row < 25) (h2 : 2 ≤ row) => by
    have hh := semRowsProg_findRow_hit pub H r0 c1w c2w semR B hB_sem 2 23 row hrow (by omega) h2 (by omega) (by omega)
    rw [show prefixOf [] H pub B 2 = Pf 2 from rfl, show prefixOf [] H pub B row = Pf row from rfl,
      show semR (Pf row) = semRule (Pf row) from hsemR_eq row hrow h2] at hh
    exact hh
  have hrep25 : (eval H (plainSemRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 25)))
      25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow (openRule (Pf 25)).row25))).2.1 =
      chalAt [] H pub B 25 := by
    have h := plainSemRowProg_reply_eq AspisRR.RoundKS23.node pub H (Pf 25) (prefix_statement [] H pub B 25)
      25 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 25 (Pf 25))
      (CircleRecordCodec.message (openRule (Pf 25)).row25)
      (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ _ (circleRow_frame_bytes 0 _)
    rw [chalAt, msgAt]; exact h
  have hP26 : (Pf 25).ext (.payload (CircleRecordCodec.message (openRule (Pf 25)).row25))
      (chalAt [] H pub B 25) = Pf 26 := by
    have hm : rowMsg [] B 25 (Pf 25) = .payload (CircleRecordCodec.message (openRule (Pf 25)).row25) := by
      simp [rowMsg, B, baseRuleCausal]
    rw [← hm]; exact prefix_succ_eq H pub B 25
  have hrep26 : (eval H (reseedSemRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 26)))
      (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow (openRule (Pf 26)).row26))).2.1 =
      chalAt [] H pub B 26 := by
    have h := reseedSemRowProg_reply_eq AspisRR.RoundKS23.node pub H (Pf 26) (prefix_statement [] H pub B 26)
      (rowMsg [] B 26 (Pf 26)) (CircleRecordCodec.message (openRule (Pf 26)).row26)
      (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ _ (circleRow_frame_bytes 1 _)
    rw [chalAt, msgAt]; exact h
  have hP27 : (Pf 26).ext (.payload (CircleRecordCodec.message (openRule (Pf 26)).row26))
      (chalAt [] H pub B 26) = Pf 27 := by
    have hm : rowMsg [] B 26 (Pf 26) = .payload (CircleRecordCodec.message (openRule (Pf 26)).row26) := by
      simp [rowMsg, B, baseRuleCausal]
    rw [← hm]; exact prefix_succ_eq H pub B 26
  have hrep27 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 27)))
      27 (OpeningRecordCodec.encodePayload .gamma (openRule (Pf 27)).row27))).2.1 =
      chalAt [] H pub B 27 := by
    have h := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (Pf 27)
      27 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 27 (Pf 27))
      (OpeningRecordCodec.message (openRule (Pf 27)).row27)
      (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ (openRow_frame_bytes .gamma _)
    rw [chalAt, msgAt]; exact h
  have hP28 : (Pf 27).ext (.payload (OpeningRecordCodec.message (openRule (Pf 27)).row27))
      (chalAt [] H pub B 27) = Pf 28 := by
    have hm : rowMsg [] B 27 (Pf 27) = .payload (OpeningRecordCodec.message (openRule (Pf 27)).row27) := by
      simp [rowMsg, B, baseRuleCausal]
    rw [← hm]; exact prefix_succ_eq H pub B 27
  have hrep28 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 28)))
      28 (OpeningRecordCodec.encodePayload .kappa (openRule (Pf 28)).row28))).2.1 =
      chalAt [] H pub B 28 := by
    have h := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (Pf 28)
      28 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 28 (Pf 28))
      (OpeningRecordCodec.message (openRule (Pf 28)).row28)
      (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ (openRow_frame_bytes .kappa _)
    rw [chalAt, msgAt]; exact h
  have hP29 : (Pf 28).ext (.payload (OpeningRecordCodec.message (openRule (Pf 28)).row28))
      (chalAt [] H pub B 28) = Pf 29 := by
    have hm : rowMsg [] B 28 (Pf 28) = .payload (OpeningRecordCodec.message (openRule (Pf 28)).row28) := by
      simp [rowMsg, B, baseRuleCausal]
    rw [← hm]; exact prefix_succ_eq H pub B 28
  have hrep29 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 29)))
      29 (OpeningRecordCodec.encodePayload .first (openRule (Pf 29)).row29))).2.1 =
      chalAt [] H pub B 29 := by
    have h := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (Pf 29)
      29 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 29 (Pf 29))
      (OpeningRecordCodec.message (openRule (Pf 29)).row29)
      (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ (openRow_frame_bytes .first _)
    rw [chalAt, msgAt]; exact h
  have hP30 : (Pf 29).ext (.payload (OpeningRecordCodec.message (openRule (Pf 29)).row29))
      (chalAt [] H pub B 29) = Pf 30 := by
    have hm : rowMsg [] B 29 (Pf 29) = .payload (OpeningRecordCodec.message (openRule (Pf 29)).row29) := by
      simp [rowMsg, B, baseRuleCausal]
    rw [← hm]; exact prefix_succ_eq H pub B 29
  have hp2a_eq : p2a = (r1, c2w, Pf 30,
      (eval H p1).2.2 ++
      (eval H (semRowsProg pub r0 c1w c2w semR 2 23 (Pf 2))).2.2 ++
      (eval H (plainSemRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 25)))
        25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow (openRule (Pf 25)).row25))).2.2 ++
      (eval H (reseedSemRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 26)))
        (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow (openRule (Pf 26)).row26))).2.2 ++
      (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 27)))
        27 (OpeningRecordCodec.encodePayload .gamma (openRule (Pf 27)).row27))).2.2 ++
      (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 28)))
        28 (OpeningRecordCodec.encodePayload .kappa (openRule (Pf 28)).row28))).2.2 ++
      (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 29)))
        29 (OpeningRecordCodec.encodePayload .first (openRule (Pf 29)).row29))).2.2) := by
    have hres := phase2a_bind_eval H pub r0 c1w c2w p1 semOfR1 open0 (Pf 2)
      r1 _ (prod_eq_of_fst _ _ hp1_root)
      (Pf 25) _ (prod_eq_of_fst _ _ hP25)
      hopen25 (chalAt [] H pub B 25) _ (prod_eq_of_fst _ _ hrep25)
      (Pf 26) hP26 hopen26 (chalAt [] H pub B 26) _ (prod_eq_of_fst _ _ hrep26)
      (Pf 27) hP27 hopen27 (chalAt [] H pub B 27) _ (prod_eq_of_fst _ _ hrep27)
      (Pf 28) hP28 hopen28 (chalAt [] H pub B 28) _ (prod_eq_of_fst _ _ hrep28)
      (Pf 29) hP29 hopen29 (chalAt [] H pub B 29) _ (prod_eq_of_fst _ _ hrep29)
      (Pf 30) hP30
    dsimp only [p2a]
    rw [hp2aProg, hres]
  have hevs2a_eq : evs2a =
      (eval H p1).2.2.flatMap SEvent.erase ++
      (eval H (semRowsProg pub r0 c1w c2w semR 2 23 (Pf 2))).2.2.flatMap SEvent.erase ++
      (eval H (plainSemRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 25)))
        25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow (openRule (Pf 25)).row25))).2.2.flatMap SEvent.erase ++
      (eval H (reseedSemRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 26)))
        (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow (openRule (Pf 26)).row26))).2.2.flatMap SEvent.erase ++
      (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 27)))
        27 (OpeningRecordCodec.encodePayload .gamma (openRule (Pf 27)).row27))).2.2.flatMap SEvent.erase ++
      (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 28)))
        28 (OpeningRecordCodec.encodePayload .kappa (openRule (Pf 28)).row28))).2.2.flatMap SEvent.erase ++
      (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 29)))
        29 (OpeningRecordCodec.encodePayload .first (openRule (Pf 29)).row29))).2.2.flatMap SEvent.erase := by
    dsimp only [evs2a]
    rw [hp2a_eq]
    simp only [List.flatMap_append]
  refine ⟨by rw [hp2a_eq], by rw [hp2a_eq], by rw [hp2a_eq], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pos hpos
    rw [hevs2a_eq]
    exact findLeaf_append_left _ _ _ _ (findLeaf_append_left _ _ _ _ (findLeaf_append_left _ _ _ _
      (findLeaf_append_left _ _ _ _ (findLeaf_append_left _ _ _ _ (findLeaf_append_left _ _ _ _
        (h_findLeaf1 pos hpos))))))
  · intro tag hne pos
    rw [hevs2a_eq]
    rw [findLeaf_append_right _ _ _ _ (by
      rw [findLeaf_append_right _ _ _ _ (by
        rw [findLeaf_append_right _ _ _ _ (by
          rw [findLeaf_append_right _ _ _ _ (by
            rw [findLeaf_append_right _ _ _ _ (by
              rw [findLeaf_append_right _ _ _ _ (h_findLeafOther1 tag hne pos)]
              exact semRowsProg_findLeaf_none pub r0 c1w c2w semR H tag pos 2 23 (Pf 2))]
            simp [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findLeaf])]
          simp [reseedSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findLeaf])]
        simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findLeaf])]
      simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findLeaf])]
    simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findLeaf]
  · intro row hrow h2
    rw [hevs2a_eq]
    apply findRowBytes_append_some; apply findRowBytes_append_some; apply findRowBytes_append_some
    apply findRowBytes_append_some; apply findRowBytes_append_some
    rw [findRowBytes_append_none' _ _ _ (h_noRow1 row)]
    exact hsem_hit row hrow h2
  · rw [hevs2a_eq]
    apply findRowBytes_append_some; apply findRowBytes_append_some; apply findRowBytes_append_some; apply findRowBytes_append_some
    rw [findRowBytes_append_none' _ _ _ (by
      rw [findRowBytes_append_none' _ _ _ (h_noRow1 25)]
      exact semRowsProg_findRow_other pub r0 c1w c2w semR H 25 2 23 (Pf 2) (by omega))]
    simp only [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, findRowBytes, ↓reduceIte]
    exact congrArg some (circleRow_frame_bytes 0 _)
  · rw [hevs2a_eq]
    apply findRowBytes_append_some; apply findRowBytes_append_some; apply findRowBytes_append_some
    rw [findRowBytes_append_none' _ _ _ (by
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (h_noRow1 26)]
        exact semRowsProg_findRow_other pub r0 c1w c2w semR H 26 2 23 (Pf 2) (by omega))]
      simp [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
    simp only [reseedSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, findRowBytes, ↓reduceIte]
    exact congrArg some (circleRow_frame_bytes 1 _)
  · rw [hevs2a_eq]
    apply findRowBytes_append_some; apply findRowBytes_append_some
    rw [findRowBytes_append_none' _ _ _ (by
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (by
          rw [findRowBytes_append_none' _ _ _ (h_noRow1 27)]
          exact semRowsProg_findRow_other pub r0 c1w c2w semR H 27 2 23 (Pf 2) (by omega))]
        simp [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
      simp [reseedSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
    simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, findRowBytes, ↓reduceIte]
    exact congrArg some (openRow_frame_bytes .gamma _)
  · rw [hevs2a_eq]
    apply findRowBytes_append_some
    rw [findRowBytes_append_none' _ _ _ (by
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (by
          rw [findRowBytes_append_none' _ _ _ (by
            rw [findRowBytes_append_none' _ _ _ (h_noRow1 28)]
            exact semRowsProg_findRow_other pub r0 c1w c2w semR H 28 2 23 (Pf 2) (by omega))]
          simp [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
        simp [reseedSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
      simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
    simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, findRowBytes, ↓reduceIte]
    exact congrArg some (openRow_frame_bytes .kappa _)
  · rw [hevs2a_eq]
    rw [findRowBytes_append_none' _ _ _ (by
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (by
          rw [findRowBytes_append_none' _ _ _ (by
            rw [findRowBytes_append_none' _ _ _ (by
              rw [findRowBytes_append_none' _ _ _ (h_noRow1 29)]
              exact semRowsProg_findRow_other pub r0 c1w c2w semR H 29 2 23 (Pf 2) (by omega))]
            simp [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
          simp [reseedSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
        simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
      simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes])]
    simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, findRowBytes, ↓reduceIte]
    exact congrArg some (openRow_frame_bytes .first _)
  · intro row hrow
    rw [hevs2a_eq]
    rw [findRowBytes_append_none' _ _ _ (by
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (by
          rw [findRowBytes_append_none' _ _ _ (by
            rw [findRowBytes_append_none' _ _ _ (by
              rw [findRowBytes_append_none' _ _ _ (h_noRow1 row)]
              exact semRowsProg_findRow_other pub r0 c1w c2w semR H row 2 23 (Pf 2) (by omega))]
            simp [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes, show (25 : Nat) ≠ row by omega])]
          simp [reseedSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes, show (26 : Nat) ≠ row by omega])]
        simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes, show (27 : Nat) ≠ row by omega])]
      simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes, show (28 : Nat) ≠ row by omega])]
    simp [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, SEvent.erase, findRowBytes, show (29 : Nat) ≠ row by omega]
  · rw [hevs2a_eq]
    intro kv hkv
    simp only [List.flatMap_append, List.mem_append] at hkv
    rcases hkv with (((((hkv | hkv) | hkv) | hkv) | hkv) | hkv) | hkv
    · exact h_reads1 kv hkv
    · exact semRowsProg_reads_sound pub r0 c1w c2w semR H 2 23 (Pf 2) kv hkv
    · simp only [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at hkv; rcases hkv with rfl | rfl | rfl <;> rfl
    · simp only [reseedSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at hkv; rcases hkv with rfl | rfl | rfl | rfl <;> rfl
    · simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at hkv; rcases hkv with rfl | rfl | rfl <;> rfl
    · simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at hkv; rcases hkv with rfl | rfl | rfl <;> rfl
    · simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase, eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at hkv; rcases hkv with rfl | rfl | rfl <;> rfl
  · intro kv hkv
    rw [hevs2a_eq]
    simp only [List.flatMap_append, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hkv)))))
  · intro H_ev hag i hi2 hi30
    by_cases hi25 : i < 25
    · have hsem_eq : ∀ start count, 2 ≤ start → start + count ≤ 25 →
          (∀ kv ∈ (eval H (semRowsProg pub r0 c1w c2w semR start count (Pf start))).1, H_ev kv.1 = H kv.1) →
          ∀ j, start ≤ j → j < start + count →
            (eval H (LiteralByteSampler.samp j (Pf j) (rowMsg [] B j (Pf j))).toProgram).2 =
            (eval H_ev (LiteralByteSampler.samp j (Pf j) (rowMsg [] B j (Pf j))).toProgram).2 := by
        intro start count
        induction count generalizing start with
        | zero => intro _ _ _ j hlo hhi; omega
        | succ c ih =>
            intro h2 hhi hagS j hjlo hjhi
            have hst : start < 25 := by omega
            have hmsg : rowMsg [] B start (Pf start) =
                HonestSemanticReader.message ⟨start, hst⟩ (semR (Pf start) ⟨start, hst⟩) r0 c1w c2w := by
              simp only [rowMsg, ite_eq_right (show start ≠ 33 by omega)]
              exact hB_sem start hst h2
            have herase : LiteralTranscript.erase (rowMsg [] B start (Pf start)) =
                .payload (HonestSemanticReader.rowBytes ⟨start, hst⟩ (semR (Pf start) ⟨start, hst⟩)) := by
              rw [hmsg]; unfold HonestSemanticReader.message; rw [ite_eq_right (show start ≠ 0 by omega)]
              by_cases h2' : start = 2 <;> simp [h2', LiteralTranscript.erase]
            have hrepH := plainSemRowProg_reply_eq AspisRR.RoundKS23.node pub H (Pf start)
              (prefix_statement [] H pub B start) start (by omega) (by omega) (by omega) (by omega)
              (rowMsg [] B start (Pf start)) _ herase _ _ (semRow_frame_bytes ⟨start, hst⟩ _)
            have hrepHev := plainSemRowProg_reply_eq AspisRR.RoundKS23.node pub H_ev (Pf start)
              (prefix_statement [] H pub B start) start (by omega) (by omega) (by omega) (by omega)
              (rowMsg [] B start (Pf start)) _ herase _ _ (semRow_frame_bytes ⟨start, hst⟩ _)
            have hnext : (Pf start).ext (HonestSemanticReader.message ⟨start, hst⟩ (semR (Pf start) ⟨start, hst⟩) r0 c1w c2w)
                (eval H (plainSemRowProg AspisRR.RoundKS23.node pub
                  (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf start)))
                  start (SemanticRecordCodec.payloadTag (semR (Pf start) ⟨start, hst⟩))
                  (SemanticRecordCodec.payloadBytes (semR (Pf start) ⟨start, hst⟩)))).2.1 =
                Pf (start + 1) := by
              rw [hrepH, ← hmsg]; exact prefix_succ_eq H pub B start
            by_cases heq : j = start
            · subst heq
              have hprogEq : eval H_ev (plainSemRowProg AspisRR.RoundKS23.node pub
                    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf j)))
                    j (SemanticRecordCodec.payloadTag (semR (Pf j) ⟨j, hst⟩))
                    (SemanticRecordCodec.payloadBytes (semR (Pf j) ⟨j, hst⟩))) =
                  eval H (plainSemRowProg AspisRR.RoundKS23.node pub
                    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf j)))
                    j (SemanticRecordCodec.payloadTag (semR (Pf j) ⟨j, hst⟩))
                    (SemanticRecordCodec.payloadBytes (semR (Pf j) ⟨j, hst⟩))) := by
                apply eval_congr_log H H_ev
                intro kv hkv
                apply hagS kv
                unfold semRowsProg
                rw [dite_eq_left hst]
                simp only [eval_bind, eval_done_w17, List.append_nil, List.mem_append]
                exact Or.inl hkv
              rw [← hrepH, ← hrepHev, hprogEq]
            · apply ih (start + 1) (by omega) (by omega) ?_ j (by omega) (by omega)
              intro kv hkv
              apply hagS kv
              unfold semRowsProg
              rw [dite_eq_left hst]
              simp only [eval_bind, eval_done_w17, List.append_nil, List.mem_append]
              rw [hnext]
              exact Or.inr hkv
      apply hsem_eq 2 23 (by omega) (by omega) ?_ i hi2 hi25
      intro kv hkv
      apply hag kv
      rw [hevs2a_eq]
      simp only [List.flatMap_append, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (semRowsProg_log_sub_reads pub r0 c1w c2w semR H 2 23 (Pf 2) kv hkv))))))
    · have hiCases : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
      rcases hiCases with rfl | rfl | rfl | rfl | rfl
      · have hHev := plainSemRowProg_reply_eq AspisRR.RoundKS23.node pub H_ev (Pf 25) (prefix_statement [] H pub B 25)
          25 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 25 (Pf 25))
          (CircleRecordCodec.message (openRule (Pf 25)).row25)
          (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ _ (circleRow_frame_bytes 0 _)
        have hpeq : eval H_ev (plainSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 25)))
            25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow (openRule (Pf 25)).row25)) =
            eval H (plainSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 25)))
            25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow (openRule (Pf 25)).row25)) := by
          apply eval_congr_log H H_ev; intro kv hkv; apply hag kv
          rw [hevs2a_eq]; simp only [List.flatMap_append, List.mem_append]
          left; left; left; left; right
          simp only [plainSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil, List.cons_append,
            List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase, eventReadsNode] at hkv ⊢
          exact hkv
        rw [← hHev, hpeq, hrep25, chalAt, msgAt]
      · have hHev := reseedSemRowProg_reply_eq AspisRR.RoundKS23.node pub H_ev (Pf 26) (prefix_statement [] H pub B 26)
          (rowMsg [] B 26 (Pf 26)) (CircleRecordCodec.message (openRule (Pf 26)).row26)
          (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ _ (circleRow_frame_bytes 1 _)
        have hpeq : eval H_ev (reseedSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 26)))
            (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow (openRule (Pf 26)).row26)) =
            eval H (reseedSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 26)))
            (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow (openRule (Pf 26)).row26)) := by
          apply eval_congr_log H H_ev; intro kv hkv; apply hag kv
          rw [hevs2a_eq]; simp only [List.flatMap_append, List.mem_append]
          left; left; left; right
          simp only [reseedSemRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil, List.cons_append,
            List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase, eventReadsNode] at hkv ⊢
          exact hkv
        rw [← hHev, hpeq, hrep26, chalAt, msgAt]
      · have hHev := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H_ev (Pf 27)
          27 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 27 (Pf 27))
          (OpeningRecordCodec.message (openRule (Pf 27)).row27)
          (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ (openRow_frame_bytes .gamma _)
        have hpeq : eval H_ev (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 27)))
            27 (OpeningRecordCodec.encodePayload .gamma (openRule (Pf 27)).row27)) =
            eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 27)))
            27 (OpeningRecordCodec.encodePayload .gamma (openRule (Pf 27)).row27)) := by
          apply eval_congr_log H H_ev; intro kv hkv; apply hag kv
          rw [hevs2a_eq]; simp only [List.flatMap_append, List.mem_append]
          left; left; right
          simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil, List.cons_append,
            List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase, eventReadsNode] at hkv ⊢
          exact hkv
        rw [← hHev, hpeq, hrep27, chalAt, msgAt]
      · have hHev := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H_ev (Pf 28)
          28 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 28 (Pf 28))
          (OpeningRecordCodec.message (openRule (Pf 28)).row28)
          (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ (openRow_frame_bytes .kappa _)
        have hpeq : eval H_ev (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 28)))
            28 (OpeningRecordCodec.encodePayload .kappa (openRule (Pf 28)).row28)) =
            eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 28)))
            28 (OpeningRecordCodec.encodePayload .kappa (openRule (Pf 28)).row28)) := by
          apply eval_congr_log H H_ev; intro kv hkv; apply hag kv
          rw [hevs2a_eq]; simp only [List.flatMap_append, List.mem_append]
          left; right
          simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil, List.cons_append,
            List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase, eventReadsNode] at hkv ⊢
          exact hkv
        rw [← hHev, hpeq, hrep28, chalAt, msgAt]
      · have hHev := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H_ev (Pf 29)
          29 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 29 (Pf 29))
          (OpeningRecordCodec.message (openRule (Pf 29)).row29)
          (by simp [rowMsg, B, baseRuleCausal, LiteralTranscript.erase]) _ (openRow_frame_bytes .first _)
        have hpeq : eval H_ev (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 29)))
            29 (OpeningRecordCodec.encodePayload .first (openRule (Pf 29)).row29)) =
            eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 29)))
            29 (OpeningRecordCodec.encodePayload .first (openRule (Pf 29)).row29)) := by
          apply eval_congr_log H H_ev; intro kv hkv; apply hag kv
          rw [hevs2a_eq]; simp only [List.flatMap_append, List.mem_append]
          right
          simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil, List.cons_append,
            List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase, eventReadsNode] at hkv ⊢
          exact hkv
        rw [← hHev, hpeq, hrep29, chalAt, msgAt]

theorem wAttemptPhase2a_eq
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix) :
    wAttemptPhase2a pub k sw checks C gCol dCol reg sorted padQ salts r0 P2 =
      bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
          (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1)) fun t1 =>
        let r1' := t1.1
        let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
          C gCol dCol reg sorted padQ checks r1'
        bind (semRowsProg pub r0 (rustC1Word (mBaseOf C) (m28Of dCol)) (c2RuleOfR gCol reg sorted padQ P2) semR 2 23 P2) fun semRes =>
          let P25' := semRes.1
          let r25' := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P25').row25
          bind (plainSemRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P25'))
              25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow r25')) fun res25 =>
            let P26' := P25'.ext (.payload (CircleRecordCodec.message r25')) res25.1
            let r26' := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P26').row26
            bind (reseedSemRowProg AspisRR.RoundKS23.node pub
                (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P26'))
                (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow r26')) fun res26 =>
              let P27' := P26'.ext (.payload (CircleRecordCodec.message r26')) res26.1
              let r27' := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P27').row27
              bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                  (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P27'))
                  27 (OpeningRecordCodec.encodePayload .gamma r27')) fun res27 =>
                let P28' := P27'.ext (.payload (OpeningRecordCodec.message r27')) res27.1
                let r28' := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P28').row28
                bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P28'))
                    28 (OpeningRecordCodec.encodePayload .kappa r28')) fun res28 =>
                  let P29' := P28'.ext (.payload (OpeningRecordCodec.message r28')) res28.1
                  let r29' := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P29').row29
                  bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P29'))
                      29 (OpeningRecordCodec.encodePayload .first r29')) fun res29 =>
                    let P30' := P29'.ext (.payload (OpeningRecordCodec.message r29')) res29.1
                    Program.done (r1', c2RuleOfR gCol reg sorted padQ P2, P30',
                      t1.2 ++ semRes.2 ++ res25.2 ++ res26.2 ++ res27.2 ++ res28.2 ++ res29.2) := rfl

theorem phase2a_spec
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r2Fn : LiteralTranscript.Prefix → State)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord) :
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let c1D := HonestWordPacking.c1 c1w
    let r0 := root0OfN AspisRR.RoundKS23.node H c1D salts
    let c2Rule := c2RuleOfR gCol reg sorted padQ
    let semRule := fun P => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C gCol dCol reg sorted padQ checks (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) salts) P
    let openRule := fun P => openRuleOfRoot2 C gCol dCol reg sorted padQ (r2Fn P) P
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let c2w := c2Rule (Pf 2)
    let c2D := HonestWordPacking.c2 c2w
    let r1 := root1OfN AspisRR.RoundKS23.node H c2D salts
    let p2a := (eval H (wAttemptPhase2a pub k sw checks C gCol dCol reg sorted padQ salts r0 (Pf 2))).2
    let evs2a := p2a.2.2.2.flatMap SEvent.erase
    p2a.1 = r1 ∧
    p2a.2.1 = c2w ∧
    p2a.2.2.1 = Pf 30 ∧
    (∀ pos < 2 ^ 18, findLeaf 0xf1 pos evs2a = some (encodeC2 (c2D pos))) ∧
    (∀ tag ≠ (0xf1 : Fin 256), ∀ pos, findLeaf tag pos evs2a = none) ∧
    (∀ row (hrow : row < 25), 2 ≤ row →
      findRowBytes row evs2a = some (SemanticRecordCodec.encode (semRule (Pf row) ⟨row, hrow⟩))) ∧
    findRowBytes 25 evs2a = some (CircleRecordCodec.message (openRule (Pf 25)).row25) ∧
    findRowBytes 26 evs2a = some (CircleRecordCodec.message (openRule (Pf 26)).row26) ∧
    findRowBytes 27 evs2a = some (OpeningRecordCodec.message (openRule (Pf 27)).row27) ∧
    findRowBytes 28 evs2a = some (OpeningRecordCodec.message (openRule (Pf 28)).row28) ∧
    findRowBytes 29 evs2a = some (OpeningRecordCodec.message (openRule (Pf 29)).row29) ∧
    (∀ row ≥ 30, findRowBytes row evs2a = none) ∧
    (∀ kv ∈ evs2a.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1) ∧
    (∀ kv ∈ ((eval H (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
        (fun i => encodeC2 (c2D i)) (salts 1))).2.2.flatMap SEvent.erase).flatMap
        (eventReadsNode AspisRR.RoundKS23.node pub),
      kv ∈ evs2a.flatMap (eventReadsNode AspisRR.RoundKS23.node pub)) ∧
    (∀ H_ev, (∀ kv ∈ evs2a.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), H_ev kv.1 = H kv.1) →
      ∀ i, 2 ≤ i → i < 30 →
        (eval H (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2 =
        (eval H_ev (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2) := by
  intro c1w c1D r0 c2Rule semRule openRule B Pf c2w c2D r1 p2a evs2a
  have hc2_eq : ∀ i, 2 ≤ i → c2Rule (Pf i) = c2w := fun i h2 =>
    c2Rule_prefix_eq H pub B gCol reg sorted padQ i h2
  have hsemR_eq : ∀ i (hi : i < 25), 2 ≤ i →
      semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
        C gCol dCol reg sorted padQ checks r1 (Pf i) = semRule (Pf i) := by
    intro i _ h2
    change semRuleOfRoot1 _ _ _ _ _ _ _ _ _ _ _ _ (Pf i) =
      semRuleOfRoot1 _ _ _ _ _ _ _ _ _ _ _ (root1OfN _ _ (HonestWordPacking.c2 (c2Rule (Pf i))) salts) (Pf i)
    rw [hc2_eq i h2]
  have hp2aProg : wAttemptPhase2a pub k sw checks C gCol dCol reg sorted padQ salts r0 (Pf 2) =
      bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1 (fun i => encodeC2 (c2D i)) (salts 1)) fun t1 =>
        let r1' := t1.1
        let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
          C gCol dCol reg sorted padQ checks r1'
        bind (semRowsProg pub r0 c1w c2w semR 2 23 (Pf 2)) fun semRes =>
          let P25' := semRes.1
          let r25' := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P25').row25
          bind (plainSemRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P25'))
              25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow r25')) fun res25 =>
            let P26' := P25'.ext (.payload (CircleRecordCodec.message r25')) res25.1
            let r26' := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P26').row26
            bind (reseedSemRowProg AspisRR.RoundKS23.node pub
                (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P26'))
                (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow r26')) fun res26 =>
              let P27' := P26'.ext (.payload (CircleRecordCodec.message r26')) res26.1
              let r27' := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P27').row27
              bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                  (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P27'))
                  27 (OpeningRecordCodec.encodePayload .gamma r27')) fun res27 =>
                let P28' := P27'.ext (.payload (OpeningRecordCodec.message r27')) res27.1
                let r28' := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P28').row28
                bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P28'))
                    28 (OpeningRecordCodec.encodePayload .kappa r28')) fun res28 =>
                  let P29' := P28'.ext (.payload (OpeningRecordCodec.message r28')) res28.1
                  let r29' := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P29').row29
                  bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P29'))
                      29 (OpeningRecordCodec.encodePayload .first r29')) fun res29 =>
                    let P30' := P29'.ext (.payload (OpeningRecordCodec.message r29')) res29.1
                    Program.done (r1', c2w, P30',
                      t1.2 ++ semRes.2 ++ res25.2 ++ res26.2 ++ res27.2 ++ res28.2 ++ res29.2) := by
    refine (wAttemptPhase2a_eq pub k sw checks C gCol dCol reg sorted padQ salts r0 (Pf 2)).trans ?_
    refine congrArg₂ AspisV8R19.OracleProgramOps.bind ?_ ?_
    · refine congrArg (fun fn => commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1 fn (salts 1)) ?_
      rfl
    · rfl
  exact phase2a_spec_abstract pub H r0 r1 c1w c2w c2D c2Rule semRule
    (semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc C gCol dCol reg sorted padQ checks)
    openRule (openRuleOfRoot2 C gCol dCol reg sorted padQ 0) vRule
    (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1 (fun i => encodeC2 (c2D i)) (salts 1))
    (commitFullTreeProg_root1 AspisRR.RoundKS23.node pub H k c2D salts)
    (commitFullTreeProg_findLeaf AspisRR.RoundKS23.node pub H ⟨k, 1⟩ .C2 0xf1 (fun i => encodeC2 (c2D i)) (salts 1))
    (fun tag hne pos => commitFullTreeProg_findLeaf_other AspisRR.RoundKS23.node pub H ⟨k, 1⟩ .C2 0xf1 tag hne.symm
      (fun i => encodeC2 (c2D i)) (salts 1) pos)
    (commitFullTreeProg_no_row AspisRR.RoundKS23.node pub H ⟨k, 1⟩ .C2 0xf1 (fun i => encodeC2 (c2D i)) (salts 1))
    (commitFullTreeProg_reads_sound AspisRR.RoundKS23.node pub H ⟨k, 1⟩ .C2 0xf1 (fun i => encodeC2 (c2D i)) (salts 1))
    B rfl Pf rfl hsemR_eq hc2_eq
    (openRuleOfRoot2_eq_low C gCol dCol reg sorted padQ 0 (r2Fn (Pf 25)) (Pf 25)).1
    (openRuleOfRoot2_eq_low C gCol dCol reg sorted padQ 0 (r2Fn (Pf 26)) (Pf 26)).2.1
    (openRuleOfRoot2_eq_low C gCol dCol reg sorted padQ 0 (r2Fn (Pf 27)) (Pf 27)).2.2.1
    (openRuleOfRoot2_eq_low C gCol dCol reg sorted padQ 0 (r2Fn (Pf 28)) (Pf 28)).2.2.2.1
    (openRuleOfRoot2_eq_low C gCol dCol reg sorted padQ 0 (r2Fn (Pf 29)) (Pf 29)).2.2.2.2
    (wAttemptPhase2a pub k sw checks C gCol dCol reg sorted padQ salts r0 (Pf 2))
    hp2aProg p2a rfl evs2a rfl

end AspisRefine.HonestConcreteCompleteW17
