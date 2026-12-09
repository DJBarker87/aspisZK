import AspisHonestConcreteFullProviderG32
import AspisHonestConcretePhase3W17

/-! G32, part 3 (3 December 2026): Generic completeness (`completeness_wallet_fullGen`),
acceptance (`wAttemptFullGen_accepts`), and 11-disjunct refusal decomposition
(`attemptRefusedFullGen_iff`) for `wAttemptFullGen` / `honestEventsFullGen` / `byteOutputFull`,
reusing W17's `phase1_spec`, `phase2a_spec`, `phase2b_spec`, `wAttempt_phase3_pre33`,
`wAttempt_phase3_hrec`, and `explicit_accept_ks23` with NO acceptance hypothesis and NO new premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestConcreteFullG32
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
open HonestMerkleWireW5 HonestFrontCausalW13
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
open AspisRefine.HonestConcreteProviderW17
open AspisRefine.HonestConcreteCompleteW17
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings
attribute [local instance] Classical.propDecidable

/-! ### 1. Prefix-extension injectivity and abstract Phase 2a split -/

private theorem prefix_ext_inj {P1 P2 : LiteralTranscript.Prefix}
    {m1 m2 : LiteralTranscript.Message} {c1 c2 : LiteralTranscript.Challenge}
    (h : P1.ext m1 c1 = P2.ext m2 c2) : P1 = P2 := by
  rcases P1 with ⟨pub1, rs1⟩
  rcases P2 with ⟨pub2, rs2⟩
  injection h with hpub hrs
  subst hpub
  have hrs' : rs1 = rs2 := List.append_inj_left' hrs rfl
  subst hrs'
  rfl

private theorem phase2a_split_abstract
    (H : Bytes → State) (pub : AspisRR.Public)
    (r0 : State) (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (p1 : Program Bytes State (State × List SEvent))
    (semOfR1 : State → LiteralTranscript.Prefix → (i : Fin 25) → SemanticRecordCodec.RowPayload i)
    (open0 : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (P2 : LiteralTranscript.Prefix) :
    let pSem := bind p1 fun t1 =>
      bind (semRowsProg pub r0 c1w c2w (semOfR1 t1.1) 2 23 P2) fun semRes =>
        Program.done (t1.1, c2w, semRes.1, t1.2 ++ semRes.2)
    let pCirc (P25 : LiteralTranscript.Prefix) :=
      let r25 := (open0 P25).row25
      bind (plainSemRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P25))
          25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow r25)) fun res25 =>
        let P26 := P25.ext (.payload (CircleRecordCodec.message r25)) res25.1
        let r26 := (open0 P26).row26
        bind (reseedSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P26))
            (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow r26)) fun res26 =>
          let P27 := P26.ext (.payload (CircleRecordCodec.message r26)) res26.1
          Program.done (P27, res25.2 ++ res26.2)
    let pOpen (P27 : LiteralTranscript.Prefix) :=
      let r27 := (open0 P27).row27
      bind (plainOpenRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P27))
          27 (OpeningRecordCodec.encodePayload .gamma r27)) fun res27 =>
        let P28 := P27.ext (.payload (OpeningRecordCodec.message r27)) res27.1
        let r28 := (open0 P28).row28
        bind (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P28))
            28 (OpeningRecordCodec.encodePayload .kappa r28)) fun res28 =>
          let P29 := P28.ext (.payload (OpeningRecordCodec.message r28)) res28.1
          let r29 := (open0 P29).row29
          bind (plainOpenRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P29))
              29 (OpeningRecordCodec.encodePayload .first r29)) fun res29 =>
            let P30 := P29.ext (.payload (OpeningRecordCodec.message r29)) res29.1
            Program.done (P30, res27.2 ++ res28.2 ++ res29.2)
    let pFull := bind p1 fun t1 =>
      bind (semRowsProg pub r0 c1w c2w (semOfR1 t1.1) 2 23 P2) fun semRes =>
        let P25 := semRes.1
        let r25 := (open0 P25).row25
        bind (plainSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P25))
            25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow r25)) fun res25 =>
          let P26 := P25.ext (.payload (CircleRecordCodec.message r25)) res25.1
          let r26 := (open0 P26).row26
          bind (reseedSemRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P26))
              (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow r26)) fun res26 =>
            let P27 := P26.ext (.payload (CircleRecordCodec.message r26)) res26.1
            let r27 := (open0 P27).row27
            bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P27))
                27 (OpeningRecordCodec.encodePayload .gamma r27)) fun res27 =>
              let P28 := P27.ext (.payload (OpeningRecordCodec.message r27)) res27.1
              let r28 := (open0 P28).row28
              bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                  (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P28))
                  28 (OpeningRecordCodec.encodePayload .kappa r28)) fun res28 =>
                let P29 := P28.ext (.payload (OpeningRecordCodec.message r28)) res28.1
                let r29 := (open0 P29).row29
                bind (plainOpenRowProg AspisRR.RoundKS23.node pub
                    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P29))
                    29 (OpeningRecordCodec.encodePayload .first r29)) fun res29 =>
                  let P30 := P29.ext (.payload (OpeningRecordCodec.message r29)) res29.1
                  Program.done (t1.1, c2w, P30, t1.2 ++ semRes.2 ++ res25.2 ++ res26.2 ++ res27.2 ++ res28.2 ++ res29.2)
    let s := (eval H pSem).2
    let c := (eval H (pCirc s.2.2.1)).2
    let o := (eval H (pOpen c.1)).2
    (eval H pFull).2 = (s.1, s.2.1, o.1, (s.2.2.2 ++ c.2) ++ o.2) ∧
    (∃ m25 c25 m26 c26, c.1 = (s.2.2.1.ext m25 c25).ext m26 c26) ∧
    (∃ m27 c27 m28 c28 m29 c29, o.1 = ((c.1.ext m27 c27).ext m28 c28).ext m29 c29) := by
  dsimp only
  simp only [eval_bind, eval, List.append_assoc]
  exact ⟨trivial, ⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, _, _, rfl⟩⟩

private theorem wAttemptPhase2aSem_eq
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix) :
    wAttemptPhase2aSem pub k sw checks C gCol dCol reg sorted padQ salts r0 P2 =
      bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
          (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1)) fun t1 =>
        bind (semRowsProg pub r0 (rustC1Word (mBaseOf C) (m28Of dCol)) (c2RuleOfR gCol reg sorted padQ P2)
            (semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc C gCol dCol reg sorted padQ checks t1.1) 2 23 P2) fun semRes =>
          Program.done (t1.1, c2RuleOfR gCol reg sorted padQ P2, semRes.1, t1.2 ++ semRes.2) := rfl

private theorem wAttemptPhase2aCircle_eq
    (pub : AspisRR.Public)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P25 : LiteralTranscript.Prefix) :
    wAttemptPhase2aCircle pub C gCol dCol reg sorted padQ P25 =
      let r25 := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P25).row25
      bind (plainSemRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P25))
          25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow r25)) fun res25 =>
        let P26 := P25.ext (.payload (CircleRecordCodec.message r25)) res25.1
        let r26 := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P26).row26
        bind (reseedSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P26))
            (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow r26)) fun res26 =>
          let P27 := P26.ext (.payload (CircleRecordCodec.message r26)) res26.1
          Program.done (P27, res25.2 ++ res26.2) := rfl

private theorem wAttemptPhase2aOpen_eq
    (pub : AspisRR.Public)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (P27 : LiteralTranscript.Prefix) :
    wAttemptPhase2aOpen pub C gCol dCol reg sorted padQ P27 =
      let r27 := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P27).row27
      bind (plainOpenRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P27))
          27 (OpeningRecordCodec.encodePayload .gamma r27)) fun res27 =>
        let P28 := P27.ext (.payload (OpeningRecordCodec.message r27)) res27.1
        let r28 := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P28).row28
        bind (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P28))
            28 (OpeningRecordCodec.encodePayload .kappa r28)) fun res28 =>
          let P29 := P28.ext (.payload (OpeningRecordCodec.message r28)) res28.1
          let r29 := (openRuleOfRoot2 C gCol dCol reg sorted padQ 0 P29).row29
          bind (plainOpenRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P29))
              29 (OpeningRecordCodec.encodePayload .first r29)) fun res29 =>
            let P30 := P29.ext (.payload (OpeningRecordCodec.message r29)) res29.1
            Program.done (P30, res27.2 ++ res28.2 ++ res29.2) := rfl

private theorem phase2a_split_concrete
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (H : Bytes → State) (pub : AspisRR.Public) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix) :
    ∃ (s : State × LiteralTranscript.C2Word × LiteralTranscript.Prefix × List SEvent)
      (c : LiteralTranscript.Prefix × List SEvent)
      (o : LiteralTranscript.Prefix × List SEvent),
      s = (eval H (wAttemptPhase2aSem pub k sw checks C gCol dCol reg sorted padQ salts r0 P2)).2 ∧
      c = (eval H (wAttemptPhase2aCircle pub C gCol dCol reg sorted padQ s.2.2.1)).2 ∧
      o = (eval H (wAttemptPhase2aOpen pub C gCol dCol reg sorted padQ c.1)).2 ∧
      (eval H (wAttemptPhase2a pub k sw checks C gCol dCol reg sorted padQ salts r0 P2)).2 =
        (s.1, s.2.1, o.1, (s.2.2.2 ++ c.2) ++ o.2) ∧
      (∃ m25 c25 m26 c26, c.1 = (s.2.2.1.ext m25 c25).ext m26 c26) ∧
      (∃ m27 c27 m28 c28 m29 c29, o.1 = ((c.1.ext m27 c27).ext m28 c28).ext m29 c29) := by
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  rw [wAttemptPhase2a_eq, wAttemptPhase2aSem_eq, wAttemptPhase2aCircle_eq, wAttemptPhase2aOpen_eq]
  exact phase2a_split_abstract H pub r0 (rustC1Word (mBaseOf C) (m28Of dCol)) (c2RuleOfR gCol reg sorted padQ P2)
    (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
      (fun i => encodeC2 (HonestWordPacking.c2 (c2RuleOfR gCol reg sorted padQ P2) i)) (salts 1))
    (fun r1' => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc C gCol dCol reg sorted padQ checks r1')
    (openRuleOfRoot2 C gCol dCol reg sorted padQ 0) P2

private theorem phase3FullGen_eval_step
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (slicer : CoinSlicer) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (H : Bytes → State) (coins : Bytes)
    (sw : SourcePubWitness x w) (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 r1 r2 : State) (c2w : LiteralTranscript.C2Word) (vw : LiteralTranscript.VWord)
    (P32 : LiteralTranscript.Prefix) (evsSoFar : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15)
    (rep32 : LiteralTranscript.Challenge) (evs32 : List SEvent)
    (hres32 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P32))
        32 (OpeningRecordCodec.encodePayload .rho ()))).2 = (rep32, evs32))
    (P33 : LiteralTranscript.Prefix) (hP33 : P32.ext (.payload rhoMsg) rep32 = P33)
    (q : Fin 22 → Fin 262144)
    (hq33 : OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix P33)) = some q) :
    let out := (eval H (wAttemptPhase3FullGen slicer gs pub coins sw checks C gCol dCol
      reg sorted padQ salts r0 r1 r2 c2w vw P32 evsSoFar aud)).2
    (RefusedTraceGuardGen gs P33 q → out = .rejected (evsSoFar ++ evs32) aud) ∧
    (¬ RefusedTraceGuardGen gs P33 q → RefusedGuard4Gen gs P33 q → out = .rejected (evsSoFar ++ evs32) aud) ∧
    (¬ RefusedTraceGuardGen gs P33 q → ¬ RefusedGuard4Gen gs P33 q → RefusedNonDegenerateCheckGen gs P33 q →
      out = .rejected (evsSoFar ++ evs32) aud) ∧
    (¬ RefusedTraceGuardGen gs P33 q → ¬ RefusedGuard4Gen gs P33 q → ¬ RefusedNonDegenerateCheckGen gs P33 q →
      let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
      let c1D := HonestWordPacking.c1 c1w
      let c2D := HonestWordPacking.c2 c2w
      let vD := HonestFoldedPadded.foldedPadded vw
      let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
        C gCol dCol reg sorted padQ checks r1
      let openR := openRuleOfRoot2 C gCol dCol reg sorted padQ r2
      let evsPre33 := evsSoFar ++ evs32
      let H_ev := oracleOfEvents AspisRR.RoundKS23.node pub (evsPre33.flatMap SEvent.erase)
      let n0 := merkleN0 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
      let n1 := merkleN1 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
      let n2 := merkleN2 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
      let B_ev := baseRuleCausal semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
        (vRuleOfR C gCol dCol reg sorted padQ)
      let pre_ev := preC semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
        (vRuleOfR C gCol dCol reg sorted padQ) H_ev pub
        (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2
      let semC_ev := semC semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
        (vRuleOfR C gCol dCol reg sorted padQ) H_ev pub
      let oC_ev := oC semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
        (vRuleOfR C gCol dCol reg sorted padQ) H_ev pub
      ∀ pre sem o (rhoV : EW) data,
        pre_ev = pre → semC_ev = sem → oC_ev = o → chalVal rep32 = rhoV →
        dataOf (S0 pre) H_ev pub B_ev o semR ⟨S0 pre, sem⟩ q = data →
        let F := natVec data.f
        let U := uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)
        let ab33 := (AspisR33.read33 (S0 pre) P33).getD (0, 0)
        let m33 := AspisR33.derived33 (S0 pre) P33
        ∀ (rep33 : LiteralTranscript.Challenge) (evs33 : List SEvent),
          (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P33))
              33 (AspisR33.claimsPayload ab33.1 ab33.2))).2 = (rep33, evs33) →
          ∀ (P34 : LiteralTranscript.Prefix), P33.ext m33 rep33 = P34 →
          ∀ (P40 : LiteralTranscript.Prefix) (evsFin : List SEvent),
            (eval H (finalRowsProg pub F U 34 6 P34)).2 = (P40, evsFin) →
          ∀ (inp : Input) (tr : RawCutTranscriptRun.ErasedPrefix) (p : Parsed),
            reconstructInputW17 slicer pub coins ((evsPre33 ++ evs33 ++ evsFin).flatMap SEvent.erase) =
              some (inp, tr, p, q) →
            out = .accepted (evsPre33 ++ evs33 ++ evsFin) aud inp) := by
  intro out
  dsimp only [out]
  unfold wAttemptPhase3FullGen
  simp only [eval_bind, hres32, hP33, hq33]
  refine ⟨fun htg => by simp only [htg, ↓reduceIte, eval],
    fun htg hg4 => by simp only [htg, hg4, ↓reduceIte, eval],
    fun htg hg4 hnd => by simp only [htg, hg4, hnd, ↓reduceIte, eval], ?_⟩
  intro htg hg4 hnd pre sem o rhoV data hpre hsem ho hrho hdata rep33 evs33 hres33 P34 hP34 P40 evsFin hfin inp tr p hrec
  simp only [htg, hg4, hnd, ↓reduceIte]
  rw [hpre, hsem, ho, hdata, hrho]
  simp only [eval_bind, hres33, hP34, hfin, hrec, eval]

private theorem attemptRefusedFullGen_iff_exists
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes) (H : Bytes → State) (k : Nat) :
    attemptRefusedFullGen slicer ms gs pub w coins H k ↔
      ∃ evs aud, (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2 =
        .rejected evs aud := by
  unfold attemptRefusedFullGen
  generalize (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2 = o
  cases o with
  | accepted _ _ _ => exact ⟨False.elim, fun ⟨_, _, h⟩ => nomatch h⟩
  | rejected evs aud => exact ⟨fun _ => ⟨evs, aud, rfl⟩, fun _ => trivial⟩

private theorem rejected_branch_goal {o : AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input}
    {evs aud} (h : o = .rejected evs aud) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    {P : Prop} (hP : P) :
    (∀ evs' aud' inp', o = .accepted evs' aud' inp' → Accepts D H inp') ∧
    ((∃ evs' aud', o = .rejected evs' aud') ↔ P) :=
  ⟨fun _ _ _ hacc => (by rw [h] at hacc; cases hacc),
    ⟨fun _ => hP, fun _ => ⟨evs, aud, h⟩⟩⟩

private theorem wAttemptFullGen_valid_eq
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Nat) :
    let k8 : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    let rand := slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    let sw := chooseSourcePub x w hw
    let T := honestTrace x w hw.1
    let reg := honestReg x T
    let sched := reg.map HelperColumnW8.RLink.row
    let sorted := ActiveW10.schedRows sched
    let checks := PublicW12.publicChecks_of_wallet_w12
      sw.sp x w hw.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let padQ := HonestHelperW2.samplePad rand.padDraws
    let evPre := (eval H (prefixProg pub k rand.maskNonce)).2.2.2
    let defAud : CompleteV2.Attempt CompilationW15 :=
      ⟨(x, w), R0P.SemSource.qm31Rank.symm 0, R0P.SemSource.qm31Rank.symm 0⟩
    (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2 =
      if RefusedMaskSampler ms coins k8 then .rejected [evPre] defAud
      else if RefusedDSampler ms coins k8 then .rejected [evPre] defAud
      else (eval H (bind (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts) fun p1 =>
        let r0' := p1.1
        let P2 := p1.2.1
        let lam' := p1.2.2.1
        let chi' := p1.2.2.2.1
        let evs1 := evPre :: p1.2.2.2.2
        let aud : CompleteV2.Attempt CompilationW15 :=
          ⟨(x, w), R0P.SemSource.qm31Rank.symm lam', R0P.SemSource.qm31Rank.symm chi'⟩
        if RefusedPoleTest T lam' chi' then
          Program.done (.rejected evs1 aud)
        else
          bind (wAttemptPhase2aSem pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0' P2) fun p2s =>
            let r1 := p2s.1
            let c2w := p2s.2.1
            let P25 := p2s.2.2.1
            let evs24 := evs1 ++ p2s.2.2.2
            if RefusedExtraMaskFullRank P25 then
              Program.done (.rejected evs24 aud)
            else if RefusedTraceGuardEarly16Gen gs P25 then
              Program.done (.rejected evs24 aud)
            else if RefusedRoundGuard3Gen gs P25 then
              Program.done (.rejected evs24 aud)
            else
              bind (wAttemptPhase2aCircle pub C rand.gCol dCol reg sorted padQ P25) fun p2c =>
                let P27 := p2c.1
                let evs26 := evs24 ++ p2c.2
                if RefusedEqualCirclePoints P27 then
                  Program.done (.rejected evs26 aud)
                else
                  bind (wAttemptPhase2aOpen pub C rand.gCol dCol reg sorted padQ P27) fun p2o =>
                    let P30 := p2o.1
                    let evs2a := evs26 ++ p2o.2
                    bind (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts P30) fun p2b =>
                      let r2 := p2b.1
                      let vw := p2b.2.1
                      let P32 := p2b.2.2.1
                      let ch31 := p2b.2.2.2.1
                      let evs2b := evs2a ++ p2b.2.2.2.2
                      if RefusedRow31Sampler ch31 then
                        Program.done (.rejected evs2b aud)
                      else
                        wAttemptPhase3FullGen slicer gs pub coins sw checks C
                          rand.gCol dCol reg sorted padQ rand.salts r0' r1 r2 c2w vw P32 evs2b aud)).2 := by
  intro k8 rand sw T reg sched sorted checks C dCol padQ evPre defAud
  have hvalid : pub.tag = 2 ∧ ∃ x', SemanticPublicWire.parsePublic pub.pubBytes = some x' ∧ WalletHonest20 x' w :=
    ⟨htag, x, hpubW, hw⟩
  have hxEq : Classical.choose hvalid.2 = x :=
    Option.some.inj ((Classical.choose_spec hvalid.2).1.symm.trans hpubW)
  let body (x' : R0P.Public SemanticPublicWire.M31) (hw' : WalletHonest20 x' w) :=
    let sw' := chooseSourcePub x' w hw'
    let T' := honestTrace x' w hw'.1
    let reg' := honestReg x' T'
    let sched' := reg'.map HelperColumnW8.RLink.row
    let sorted' := ActiveW10.schedRows sched'
    let checks' := PublicW12.publicChecks_of_wallet_w12
      sw'.sp x' w hw'.1 sw'.hpub sw'.pc sw'.hprov sw'.hfeeCanon
    let C' := rustMaskedTrace T' rand.m
    let defAud' : CompleteV2.Attempt CompilationW15 :=
      ⟨(x', w), R0P.SemSource.qm31Rank.symm 0, R0P.SemSource.qm31Rank.symm 0⟩
    (eval H (if RefusedMaskSampler ms coins k8 then Program.done (.rejected [evPre] defAud')
      else if RefusedDSampler ms coins k8 then Program.done (.rejected [evPre] defAud')
      else bind (wAttemptPhase1 pub k sw' checks' C' rand.gCol dCol reg' sorted' padQ rand.salts) fun p1 =>
        let r0' := p1.1
        let P2 := p1.2.1
        let lam' := p1.2.2.1
        let chi' := p1.2.2.2.1
        let evs1 := evPre :: p1.2.2.2.2
        let aud : CompleteV2.Attempt CompilationW15 :=
          ⟨(x', w), R0P.SemSource.qm31Rank.symm lam', R0P.SemSource.qm31Rank.symm chi'⟩
        if RefusedPoleTest T' lam' chi' then
          Program.done (.rejected evs1 aud)
        else
          bind (wAttemptPhase2aSem pub k sw' checks' C' rand.gCol dCol reg' sorted' padQ rand.salts r0' P2) fun p2s =>
            let r1 := p2s.1
            let c2w := p2s.2.1
            let P25 := p2s.2.2.1
            let evs24 := evs1 ++ p2s.2.2.2
            if RefusedExtraMaskFullRank P25 then
              Program.done (.rejected evs24 aud)
            else if RefusedTraceGuardEarly16Gen gs P25 then
              Program.done (.rejected evs24 aud)
            else if RefusedRoundGuard3Gen gs P25 then
              Program.done (.rejected evs24 aud)
            else
              bind (wAttemptPhase2aCircle pub C' rand.gCol dCol reg' sorted' padQ P25) fun p2c =>
                let P27 := p2c.1
                let evs26 := evs24 ++ p2c.2
                if RefusedEqualCirclePoints P27 then
                  Program.done (.rejected evs26 aud)
                else
                  bind (wAttemptPhase2aOpen pub C' rand.gCol dCol reg' sorted' padQ P27) fun p2o =>
                    let P30 := p2o.1
                    let evs2a := evs26 ++ p2o.2
                    bind (wAttemptPhase2b pub k C' rand.gCol dCol reg' sorted' padQ rand.salts P30) fun p2b =>
                      let r2 := p2b.1
                      let vw := p2b.2.1
                      let P32 := p2b.2.2.1
                      let ch31 := p2b.2.2.2.1
                      let evs2b := evs2a ++ p2b.2.2.2.2
                      if RefusedRow31Sampler ch31 then
                        Program.done (.rejected evs2b aud)
                      else
                        wAttemptPhase3FullGen slicer gs pub coins sw' checks' C'
                          rand.gCol dCol reg' sorted' padQ rand.salts r0' r1 r2 c2w vw P32 evs2b aud)).2
  have hgen : ∀ x' hw', x' = x → body x' hw' = body x hw := by
    intro x' hw' hx'; subst hx'; rfl
  have hstep : (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2 = body x hw := by
    unfold wAttemptFullGen
    simp only [eval_bind, dite_eq_left hvalid]
    exact hgen (Classical.choose hvalid.2) (Classical.choose_spec hvalid.2).2 hxEq
  rw [hstep]
  dsimp only [body]
  by_cases hm : RefusedMaskSampler ms coins k8
  · simp only [hm, ↓reduceIte, eval]; rfl
  · simp only [hm, ↓reduceIte]
    by_cases hd : RefusedDSampler ms coins k8
    · simp only [hd, ↓reduceIte, eval]; rfl
    · simp only [hd, ↓reduceIte]; rfl

private theorem wAttemptFullGen_phase1_step
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Nat)
    (hm : ¬ RefusedMaskSampler ms coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩)
    (hd : ¬ RefusedDSampler ms coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩)
    (r0 : State) (P2 : LiteralTranscript.Prefix) (lam chi : QM31Exact) (evsP1 : List SEvent)
    (hp1 : (eval H (wAttemptPhase1 pub k (chooseSourcePub x w hw)
      (PublicW12.publicChecks_of_wallet_w12 (chooseSourcePub x w hw).sp x w hw.1
        (chooseSourcePub x w hw).hpub (chooseSourcePub x w hw).pc (chooseSourcePub x w hw).hprov
        (chooseSourcePub x w hw).hfeeCanon)
      (rustMaskedTrace (honestTrace x w hw.1) (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).m)
      (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).gCol
      (balancedD (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).dRaw)
      (honestReg x (honestTrace x w hw.1))
      (ActiveW10.schedRows ((honestReg x (honestTrace x w hw.1)).map HelperColumnW8.RLink.row))
      (HonestHelperW2.samplePad (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).padDraws)
      (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).salts)).2 = (r0, P2, lam, chi, evsP1)) :
    let rand := slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    let sw := chooseSourcePub x w hw
    let T := honestTrace x w hw.1
    let reg := honestReg x T
    let sched := reg.map HelperColumnW8.RLink.row
    let sorted := ActiveW10.schedRows sched
    let checks := PublicW12.publicChecks_of_wallet_w12
      sw.sp x w hw.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let padQ := HonestHelperW2.samplePad rand.padDraws
    let evPre := (eval H (prefixProg pub k rand.maskNonce)).2.2.2
    let evs1 := evPre :: evsP1
    let aud : CompleteV2.Attempt CompilationW15 :=
      ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
    (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2 =
      if RefusedPoleTest T lam chi then .rejected evs1 aud
      else (eval H (bind (wAttemptPhase2aSem pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 P2) fun p2s =>
        let r1 := p2s.1
        let c2w := p2s.2.1
        let P25 := p2s.2.2.1
        let evs24 := evs1 ++ p2s.2.2.2
        if RefusedExtraMaskFullRank P25 then
          Program.done (.rejected evs24 aud)
        else if RefusedTraceGuardEarly16Gen gs P25 then
          Program.done (.rejected evs24 aud)
        else if RefusedRoundGuard3Gen gs P25 then
          Program.done (.rejected evs24 aud)
        else
          bind (wAttemptPhase2aCircle pub C rand.gCol dCol reg sorted padQ P25) fun p2c =>
            let P27 := p2c.1
            let evs26 := evs24 ++ p2c.2
            if RefusedEqualCirclePoints P27 then
              Program.done (.rejected evs26 aud)
            else
              bind (wAttemptPhase2aOpen pub C rand.gCol dCol reg sorted padQ P27) fun p2o =>
                let P30 := p2o.1
                let evs2a := evs26 ++ p2o.2
                bind (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts P30) fun p2b =>
                  let r2 := p2b.1
                  let vw := p2b.2.1
                  let P32 := p2b.2.2.1
                  let ch31 := p2b.2.2.2.1
                  let evs2b := evs2a ++ p2b.2.2.2.2
                  if RefusedRow31Sampler ch31 then
                    Program.done (.rejected evs2b aud)
                  else
                    wAttemptPhase3FullGen slicer gs pub coins sw checks C
                      rand.gCol dCol reg sorted padQ rand.salts r0 r1 r2 c2w vw P32 evs2b aud)).2 := by
  intro rand sw T reg sched sorted checks C dCol padQ evPre evs1 aud
  dsimp only [rand, sw, T, reg, sched, sorted, checks, C, dCol, padQ, evPre, evs1, aud]
  have hv := wAttemptFullGen_valid_eq slicer ms gs x w pub htag hpubW hw H coins k
  dsimp only at hv
  rw [hv, ite_eq_right hm, ite_eq_right hd]
  rw [eval_bind_snd H _ _ hp1]
  by_cases hpole : RefusedPoleTest (honestTrace x w hw.1) lam chi
  · simp only [hpole, ↓reduceIte, eval_done_w17]
  · simp only [hpole, ↓reduceIte]

private theorem wAttemptFullGen_phase2s_step
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (slicer : CoinSlicer) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (H : Bytes → State) (coins : Bytes) (k : Nat)
    (sw : SourcePubWitness x w) (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix)
    (evs1 : List SEvent) (aud : CompleteV2.Attempt CompilationW15)
    (r1 : State) (c2w : LiteralTranscript.C2Word) (P25 : LiteralTranscript.Prefix) (evs2s : List SEvent)
    (hp2s : (eval H (wAttemptPhase2aSem pub k sw checks C gCol dCol reg sorted padQ salts r0 P2)).2 =
      (r1, c2w, P25, evs2s)) :
    (eval H (bind (wAttemptPhase2aSem pub k sw checks C gCol dCol reg sorted padQ salts r0 P2) fun p2s =>
      let r1' := p2s.1
      let c2w' := p2s.2.1
      let P25' := p2s.2.2.1
      let evs24 := evs1 ++ p2s.2.2.2
      if RefusedExtraMaskFullRank P25' then
        Program.done (.rejected evs24 aud)
      else if RefusedTraceGuardEarly16Gen gs P25' then
        Program.done (.rejected evs24 aud)
      else if RefusedRoundGuard3Gen gs P25' then
        Program.done (.rejected evs24 aud)
      else
        bind (wAttemptPhase2aCircle pub C gCol dCol reg sorted padQ P25') fun p2c =>
          let P27 := p2c.1
          let evs26 := evs24 ++ p2c.2
          if RefusedEqualCirclePoints P27 then
            Program.done (.rejected evs26 aud)
          else
            bind (wAttemptPhase2aOpen pub C gCol dCol reg sorted padQ P27) fun p2o =>
              let P30 := p2o.1
              let evs2a := evs26 ++ p2o.2
              bind (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30) fun p2b =>
                let r2 := p2b.1
                let vw := p2b.2.1
                let P32 := p2b.2.2.1
                let ch31 := p2b.2.2.2.1
                let evs2b := evs2a ++ p2b.2.2.2.2
                if RefusedRow31Sampler ch31 then
                  Program.done (.rejected evs2b aud)
                else
                  wAttemptPhase3FullGen slicer gs pub coins sw checks C
                    gCol dCol reg sorted padQ salts r0 r1' r2 c2w' vw P32 evs2b aud)).2 =
    let evs24 := evs1 ++ evs2s
    if RefusedExtraMaskFullRank P25 then .rejected evs24 aud
    else if RefusedTraceGuardEarly16Gen gs P25 then .rejected evs24 aud
    else if RefusedRoundGuard3Gen gs P25 then .rejected evs24 aud
    else (eval H (bind (wAttemptPhase2aCircle pub C gCol dCol reg sorted padQ P25) fun p2c =>
      let P27 := p2c.1
      let evs26 := evs24 ++ p2c.2
      if RefusedEqualCirclePoints P27 then
        Program.done (.rejected evs26 aud)
      else
        bind (wAttemptPhase2aOpen pub C gCol dCol reg sorted padQ P27) fun p2o =>
          let P30 := p2o.1
          let evs2a := evs26 ++ p2o.2
          bind (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30) fun p2b =>
            let r2 := p2b.1
            let vw := p2b.2.1
            let P32 := p2b.2.2.1
            let ch31 := p2b.2.2.2.1
            let evs2b := evs2a ++ p2b.2.2.2.2
            if RefusedRow31Sampler ch31 then
              Program.done (.rejected evs2b aud)
            else
              wAttemptPhase3FullGen slicer gs pub coins sw checks C
                gCol dCol reg sorted padQ salts r0 r1 r2 c2w vw P32 evs2b aud)).2 := by
  rw [eval_bind_snd H _ _ hp2s]
  by_cases hex : RefusedExtraMaskFullRank P25
  · simp only [hex, ↓reduceIte, eval_done_w17]
  · simp only [hex, ↓reduceIte]
    by_cases he16 : RefusedTraceGuardEarly16Gen gs P25
    · simp only [he16, ↓reduceIte, eval_done_w17]
    · simp only [he16, ↓reduceIte]
      by_cases hg3 : RefusedRoundGuard3Gen gs P25
      · simp only [hg3, ↓reduceIte, eval_done_w17]
      · simp only [hg3, ↓reduceIte]

private theorem wAttemptFullGen_phase2b_step
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (slicer : CoinSlicer) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (H : Bytes → State) (coins : Bytes) (k : Nat)
    (sw : SourcePubWitness x w) (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 r1 : State) (c2w : LiteralTranscript.C2Word) (P25 : LiteralTranscript.Prefix)
    (evs24 : List SEvent) (aud : CompleteV2.Attempt CompilationW15)
    (P27 : LiteralTranscript.Prefix) (evs2c : List SEvent)
    (hp2c : (eval H (wAttemptPhase2aCircle pub C gCol dCol reg sorted padQ P25)).2 = (P27, evs2c))
    (hec : ¬ RefusedEqualCirclePoints P27)
    (P30 : LiteralTranscript.Prefix) (evs2o : List SEvent)
    (hp2o : (eval H (wAttemptPhase2aOpen pub C gCol dCol reg sorted padQ P27)).2 = (P30, evs2o))
    (r2 : State) (vw : LiteralTranscript.VWord) (P32 : LiteralTranscript.Prefix)
    (ch31 : LiteralTranscript.Challenge) (evs2bTail : List SEvent)
    (hp2b : (eval H (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30)).2 =
      (r2, vw, P32, ch31, evs2bTail)) :
    (eval H (bind (wAttemptPhase2aCircle pub C gCol dCol reg sorted padQ P25) fun p2c =>
      let P27' := p2c.1
      let evs26 := evs24 ++ p2c.2
      if RefusedEqualCirclePoints P27' then
        Program.done (.rejected evs26 aud)
      else
        bind (wAttemptPhase2aOpen pub C gCol dCol reg sorted padQ P27') fun p2o =>
          let P30' := p2o.1
          let evs2a := evs26 ++ p2o.2
          bind (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30') fun p2b =>
            let r2' := p2b.1
            let vw' := p2b.2.1
            let P32' := p2b.2.2.1
            let ch31' := p2b.2.2.2.1
            let evs2b := evs2a ++ p2b.2.2.2.2
            if RefusedRow31Sampler ch31' then
              Program.done (.rejected evs2b aud)
            else
              wAttemptPhase3FullGen slicer gs pub coins sw checks C
                gCol dCol reg sorted padQ salts r0 r1 r2' c2w vw' P32' evs2b aud)).2 =
    let evs2b := ((evs24 ++ evs2c) ++ evs2o) ++ evs2bTail
    if RefusedRow31Sampler ch31 then .rejected evs2b aud
    else (eval H (wAttemptPhase3FullGen slicer gs pub coins sw checks C
      gCol dCol reg sorted padQ salts r0 r1 r2 c2w vw P32 evs2b aud)).2 := by
  rw [eval_bind_snd H _ _ hp2c, ite_eq_right hec]
  rw [eval_bind_snd H _ _ hp2o]
  rw [eval_bind_snd H _ _ hp2b]
  by_cases href : RefusedRow31Sampler ch31
  · simp only [href, ↓reduceIte, eval_done_w17]
  · simp only [href, ↓reduceIte]

/-! ### 2. Main causal specification for `wAttemptFullGen` (all 11 checks) -/

private abbrev RefusedDisj11
    (ms : MaskSamplers) (gs : RealGuardSuite)
    (T : R0P.Trace HonestSpend.M31)
    (Pf : Nat → LiteralTranscript.Prefix)
    (lam chi : QM31Exact) (ch31 : LiteralTranscript.Challenge)
    (coins : Bytes) (k8 : Fin 8) : Prop :=
  RefusedMaskSampler ms coins k8 ∨
  RefusedDSampler ms coins k8 ∨
  RefusedPoleTest T lam chi ∨
  RefusedExtraMaskFullRank (Pf 25) ∨
  RefusedTraceGuardEarly16Gen gs (Pf 25) ∨
  RefusedRoundGuard3Gen gs (Pf 25) ∨
  RefusedEqualCirclePoints (Pf 27) ∨
  RefusedRow31Sampler ch31 ∨
  (∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q ∧
    RefusedTraceGuardGen gs (Pf 33) q) ∨
  (∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q ∧
    RefusedGuard4Gen gs (Pf 33) q) ∨
  (∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q ∧
    RefusedNonDegenerateCheckGen gs (Pf 33) q)

private theorem wAttemptFullGen_to_phase3
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Nat) :
    let k8 : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    let rand := slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    let sw := chooseSourcePub x w hw
    let T := honestTrace x w hw.1
    let reg := honestReg x T
    let sched := reg.map HelperColumnW8.RLink.row
    let sorted := ActiveW10.schedRows sched
    let checks := PublicW12.publicChecks_of_wallet_w12
      sw.sp x w hw.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let padQ := HonestHelperW2.samplePad rand.padDraws
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let r0 := root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 c1w) rand.salts
    let c2Rule := c2RuleOfR rand.gCol reg sorted padQ
    let vRule := vRuleOfR C rand.gCol dCol reg sorted padQ
    let semRule := fun P => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C rand.gCol dCol reg sorted padQ checks
      (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts) P
    let openRule := fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
      (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
    let chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
    let out := (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2
    ((∀ evs aud inp, out = .accepted evs aud inp → Accepts D H inp) ∧
      ((∃ evs aud, out = .rejected evs aud) ↔
        RefusedDisj11 ms gs T Pf lam chi (chalAt [] H pub B 31) coins k8)) ∨
    (¬ RefusedMaskSampler ms coins k8 ∧
      ¬ RefusedDSampler ms coins k8 ∧
      ¬ RefusedPoleTest T lam chi ∧
      ¬ RefusedExtraMaskFullRank (Pf 25) ∧
      ¬ RefusedTraceGuardEarly16Gen gs (Pf 25) ∧
      ¬ RefusedRoundGuard3Gen gs (Pf 25) ∧
      ¬ RefusedEqualCirclePoints (Pf 27) ∧
      ¬ RefusedRow31Sampler (chalAt [] H pub B 31) ∧
      ∃ (evPre : SEvent) (evsP1 evsP2a evsP2b : List SEvent),
        evPre = (eval H (prefixProg pub k rand.maskNonce)).2.2.2 ∧
        evsP1 = (eval H (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts)).2.2.2.2.2 ∧
        evsP2a = (eval H (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2))).2.2.2.2 ∧
        evsP2b = (eval H (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts (Pf 30))).2.2.2.2.2 ∧
        let evs2b := ((evPre :: evsP1) ++ evsP2a) ++ evsP2b
        let aud : CompleteV2.Attempt CompilationW15 :=
          ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
        out = (eval H (wAttemptPhase3FullGen slicer gs pub coins sw checks C
          rand.gCol dCol reg sorted padQ rand.salts r0
          (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule (Pf 2))) rand.salts)
          (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule (Pf 30))) rand.salts)
          (c2Rule (Pf 2)) (vRule (Pf 30)) (Pf 32) evs2b aud)).2) := by
  intro k8 rand sw T reg sched sorted checks C dCol padQ c1w r0 c2Rule vRule semRule openRule B Pf lam chi out
  let evPre0 := (eval H (prefixProg pub k rand.maskNonce)).2.2.2
  let defAud : CompleteV2.Attempt CompilationW15 :=
    ⟨(x, w), R0P.SemSource.qm31Rank.symm 0, R0P.SemSource.qm31Rank.symm 0⟩
  -- Check 1: Mask sampler
  by_cases hm : RefusedMaskSampler ms coins k8
  · have hout_rej : out = .rejected [evPre0] defAud := by
      have hbase := wAttemptFullGen_valid_eq slicer ms gs x w pub htag hpubW hw H coins k
      dsimp only at hbase
      exact hbase.trans (ite_eq_left hm)
    exact Or.inl (rejected_branch_goal hout_rej D H (Or.inl hm))
  -- Check 2: d sampler
  by_cases hd : RefusedDSampler ms coins k8
  · have hout_rej : out = .rejected [evPre0] defAud := by
      have hbase := wAttemptFullGen_valid_eq slicer ms gs x w pub htag hpubW hw H coins k
      dsimp only at hbase
      exact hbase.trans ((ite_eq_right hm).trans (ite_eq_left hd))
    exact Or.inl (rejected_branch_goal hout_rej D H (Or.inr (Or.inl hd)))
  -- Phase 1
  have hp1 := phase1_spec pub H k sw checks C rand.gCol dCol reg sorted padQ rand.salts
    (fun P => root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts) openRule vRule
  rcases hp1 with ⟨hp1_r0, hp1_P2, hp1_lam, hp1_chi, _, _, _, _, _, _, _, _⟩
  set p1Res := (eval H (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts)).2 with hp1_def
  have hp1_tuple : p1Res = (r0, Pf 2, lam, chi, p1Res.2.2.2.2) :=
    prod5_eq p1Res hp1_r0 hp1_P2 hp1_lam hp1_chi
  let aud : CompleteV2.Attempt CompilationW15 :=
    ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
  have hstep1 : out =
      if RefusedPoleTest T lam chi then .rejected (evPre0 :: p1Res.2.2.2.2) aud
      else (eval H (bind (wAttemptPhase2aSem pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2)) fun p2s =>
        let r1 := p2s.1
        let c2w := p2s.2.1
        let P25 := p2s.2.2.1
        let evs24 := (evPre0 :: p1Res.2.2.2.2) ++ p2s.2.2.2
        if RefusedExtraMaskFullRank P25 then
          Program.done (.rejected evs24 aud)
        else if RefusedTraceGuardEarly16Gen gs P25 then
          Program.done (.rejected evs24 aud)
        else if RefusedRoundGuard3Gen gs P25 then
          Program.done (.rejected evs24 aud)
        else
          bind (wAttemptPhase2aCircle pub C rand.gCol dCol reg sorted padQ P25) fun p2c =>
            let P27 := p2c.1
            let evs26 := evs24 ++ p2c.2
            if RefusedEqualCirclePoints P27 then
              Program.done (.rejected evs26 aud)
            else
              bind (wAttemptPhase2aOpen pub C rand.gCol dCol reg sorted padQ P27) fun p2o =>
                let P30 := p2o.1
                let evs2a := evs26 ++ p2o.2
                bind (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts P30) fun p2b =>
                  let r2 := p2b.1
                  let vw := p2b.2.1
                  let P32 := p2b.2.2.1
                  let ch31 := p2b.2.2.2.1
                  let evs2b := evs2a ++ p2b.2.2.2.2
                  if RefusedRow31Sampler ch31 then
                    Program.done (.rejected evs2b aud)
                  else
                    wAttemptPhase3FullGen slicer gs pub coins sw checks C
                      rand.gCol dCol reg sorted padQ rand.salts r0 r1 r2 c2w vw P32 evs2b aud)).2 :=
    wAttemptFullGen_phase1_step slicer ms gs x w pub htag hpubW hw H coins k
      hm hd r0 (Pf 2) lam chi p1Res.2.2.2.2 hp1_tuple
  -- Check 3: Pole test
  by_cases hpole : RefusedPoleTest T lam chi
  · have hout_rej : out = .rejected (evPre0 :: p1Res.2.2.2.2) aud := by
      rw [hstep1, ite_eq_left hpole]
    exact Or.inl (rejected_branch_goal hout_rej D H (Or.inr (Or.inr (Or.inl hpole))))
  -- Phase 2a split + Phase 2a spec
  have hp2a := phase2a_spec pub H k sw checks C rand.gCol dCol reg sorted padQ rand.salts
    (fun P => root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) vRule
  rcases hp2a with ⟨hp2a_r1, hp2a_c2w, hp2a_P30, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hp2a_eqB : ∀ n, prefixOf [] H pub
      (baseRuleCausal
        (fun P => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc C rand.gCol dCol reg sorted padQ checks
          (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2RuleOfR rand.gCol reg sorted padQ P)) rand.salts) P)
        (root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol))) rand.salts)
        (rustC1Word (mBaseOf C) (m28Of dCol)) (c2RuleOfR rand.gCol reg sorted padQ)
        (fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
          (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P)
        vRule) n = Pf n := fun n => congrArg (fun s => prefixOf [] H pub s n) rfl
  have hr0_eq : root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol))) rand.salts = r0 := rfl
  have hc2Rule_eq : c2RuleOfR rand.gCol reg sorted padQ = c2Rule := rfl
  rw [hp2a_eqB, hr0_eq, hc2Rule_eq] at hp2a_r1 hp2a_c2w hp2a_P30
  have hsplit := phase2a_split_concrete H pub k sw checks C rand.gCol dCol
    reg sorted padQ rand.salts r0 (Pf 2)
  rcases hsplit with ⟨p2sRes, p2cRes, p2oRes, hp2s_def, hp2c_def, hp2o_def, hsplit_eq,
    ⟨m25, c25, m26, c26, hP27_ext⟩, ⟨m27, c27, m28, c28, m29, c29, hP30_ext⟩⟩
  set p2aRes := (eval H (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2))).2 with hp2a_def
  have hp2a_eq_split : p2aRes = (p2sRes.1, p2sRes.2.1, p2oRes.1, (p2sRes.2.2.2 ++ p2cRes.2) ++ p2oRes.2) :=
    hsplit_eq
  have hP30_eq : p2oRes.1 = Pf 30 := by
    have h := congrArg (fun t => t.2.2.1) hp2a_eq_split
    dsimp only at h
    exact h.symm.trans hp2a_P30
  have hP27_eq : p2cRes.1 = Pf 27 := by
    have h29 : Pf 30 = (Pf 29).ext (rowMsg [] B 29 (Pf 29)) (chalAt [] H pub B 29) := (prefix_succ_eq H pub B 29).symm
    have h28 : Pf 29 = (Pf 28).ext (rowMsg [] B 28 (Pf 28)) (chalAt [] H pub B 28) := (prefix_succ_eq H pub B 28).symm
    have h27 : Pf 28 = (Pf 27).ext (rowMsg [] B 27 (Pf 27)) (chalAt [] H pub B 27) := (prefix_succ_eq H pub B 27).symm
    have h30 : ((p2cRes.1.ext m27 c27).ext m28 c28).ext m29 c29 =
        (((Pf 27).ext (rowMsg [] B 27 (Pf 27)) (chalAt [] H pub B 27)).ext
          (rowMsg [] B 28 (Pf 28)) (chalAt [] H pub B 28)).ext
          (rowMsg [] B 29 (Pf 29)) (chalAt [] H pub B 29) := by
      rw [← hP30_ext, hP30_eq, h29, h28, h27]
    exact prefix_ext_inj (prefix_ext_inj (prefix_ext_inj h30))
  have hP25_eq : p2sRes.2.2.1 = Pf 25 := by
    have h26 : Pf 27 = (Pf 26).ext (rowMsg [] B 26 (Pf 26)) (chalAt [] H pub B 26) := (prefix_succ_eq H pub B 26).symm
    have h25 : Pf 26 = (Pf 25).ext (rowMsg [] B 25 (Pf 25)) (chalAt [] H pub B 25) := (prefix_succ_eq H pub B 25).symm
    have h27 : (p2sRes.2.2.1.ext m25 c25).ext m26 c26 =
        ((Pf 25).ext (rowMsg [] B 25 (Pf 25)) (chalAt [] H pub B 25)).ext
          (rowMsg [] B 26 (Pf 26)) (chalAt [] H pub B 26) := by
      rw [← hP27_ext, hP27_eq, h26, h25]
    exact prefix_ext_inj (prefix_ext_inj h27)
  have hr1_eq : p2sRes.1 = root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule (Pf 2))) rand.salts := by
    have h := congrArg Prod.fst hp2a_eq_split; dsimp only at h; exact h.symm.trans hp2a_r1
  have hc2w_eq : p2sRes.2.1 = c2Rule (Pf 2) := by
    have h := congrArg (fun t => t.2.1) hp2a_eq_split; dsimp only at h; exact h.symm.trans hp2a_c2w
  have hevs2a_eq : ((p2sRes.2.2.2 ++ p2cRes.2) ++ p2oRes.2) = p2aRes.2.2.2 := by
    have h := congrArg (fun t => t.2.2.2) hp2a_eq_split; dsimp only at h; exact h.symm
  have hp2s_tuple : p2sRes = (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule (Pf 2))) rand.salts,
      c2Rule (Pf 2), Pf 25, p2sRes.2.2.2) := prod4_eq p2sRes hr1_eq hc2w_eq hP25_eq
  have hstep2s : out =
      let evs24 := (evPre0 :: p1Res.2.2.2.2) ++ p2sRes.2.2.2
      if RefusedExtraMaskFullRank (Pf 25) then .rejected evs24 aud
      else if RefusedTraceGuardEarly16Gen gs (Pf 25) then .rejected evs24 aud
      else if RefusedRoundGuard3Gen gs (Pf 25) then .rejected evs24 aud
      else (eval H (bind (wAttemptPhase2aCircle pub C rand.gCol dCol reg sorted padQ (Pf 25)) fun p2c =>
        let P27 := p2c.1
        let evs26 := evs24 ++ p2c.2
        if RefusedEqualCirclePoints P27 then
          Program.done (.rejected evs26 aud)
        else
          bind (wAttemptPhase2aOpen pub C rand.gCol dCol reg sorted padQ P27) fun p2o =>
            let P30 := p2o.1
            let evs2a := evs26 ++ p2o.2
            bind (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts P30) fun p2b =>
              let r2 := p2b.1
              let vw := p2b.2.1
              let P32 := p2b.2.2.1
              let ch31 := p2b.2.2.2.1
              let evs2b := evs2a ++ p2b.2.2.2.2
              if RefusedRow31Sampler ch31 then
                Program.done (.rejected evs2b aud)
              else
                wAttemptPhase3FullGen slicer gs pub coins sw checks C
                  rand.gCol dCol reg sorted padQ rand.salts r0
                  (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule (Pf 2))) rand.salts)
                  r2 (c2Rule (Pf 2)) vw P32 evs2b aud)).2 := by
    rw [hstep1, ite_eq_right hpole]
    exact wAttemptFullGen_phase2s_step slicer gs pub H coins k sw checks C
      rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2) (evPre0 :: p1Res.2.2.2.2) aud
      (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule (Pf 2))) rand.salts)
      (c2Rule (Pf 2)) (Pf 25) p2sRes.2.2.2 (hp2s_def.symm.trans hp2s_tuple)
  -- Check 4: ExtraMaskFullRank
  by_cases hex : RefusedExtraMaskFullRank (Pf 25)
  · have hout_rej : out = .rejected ((evPre0 :: p1Res.2.2.2.2) ++ p2sRes.2.2.2) aud := by
      rw [hstep2s, ite_eq_left hex]
    exact Or.inl (rejected_branch_goal hout_rej D H (Or.inr (Or.inr (Or.inr (Or.inl hex)))))
  -- Check 5: TraceGuardEarly16
  by_cases he16 : RefusedTraceGuardEarly16Gen gs (Pf 25)
  · have hout_rej : out = .rejected ((evPre0 :: p1Res.2.2.2.2) ++ p2sRes.2.2.2) aud := by
      rw [hstep2s, ite_eq_right hex, ite_eq_left he16]
    exact Or.inl (rejected_branch_goal hout_rej D H (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he16))))))
  -- Check 6: RoundGuard3
  by_cases hg3 : RefusedRoundGuard3Gen gs (Pf 25)
  · have hout_rej : out = .rejected ((evPre0 :: p1Res.2.2.2.2) ++ p2sRes.2.2.2) aud := by
      rw [hstep2s, ite_eq_right hex, ite_eq_right he16, ite_eq_left hg3]
    exact Or.inl (rejected_branch_goal hout_rej D H (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg3)))))))
  -- Check 7: EqualCirclePoints
  have hp2c_tuple : (eval H (wAttemptPhase2aCircle pub C rand.gCol dCol reg sorted padQ (Pf 25))).2 = (Pf 27, p2cRes.2) := by
    rw [← hP25_eq, ← hp2c_def]; exact prod_eq_of_fst p2cRes _ hP27_eq
  by_cases hec : RefusedEqualCirclePoints (Pf 27)
  · have hout_rej : out = .rejected (((evPre0 :: p1Res.2.2.2.2) ++ p2sRes.2.2.2) ++ p2cRes.2) aud := by
      rw [hstep2s, ite_eq_right hex, ite_eq_right he16, ite_eq_right hg3]
      rw [eval_bind_snd H _ _ hp2c_tuple, ite_eq_left hec]; rfl
    exact Or.inl (rejected_branch_goal hout_rej D H (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hec))))))))
  -- Phase 2b
  have hp2b := phase2b_spec pub H k C rand.gCol dCol reg sorted padQ rand.salts semRule r0 c1w c2Rule
  rcases hp2b with ⟨hp2b_r2, hp2b_vw, hp2b_P32, hp2b_ch31, _, _, _, _, _, _, _, _⟩
  have hp2b_eqB : ∀ n, prefixOf [] H pub
      (baseRuleCausal semRule r0 c1w c2Rule
        (fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
          (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRuleOfR C rand.gCol dCol reg sorted padQ P)) rand.salts) P)
        (vRuleOfR C rand.gCol dCol reg sorted padQ)) n = Pf n := fun n => congrArg (fun s => prefixOf [] H pub s n) rfl
  have hvRule_eq : vRuleOfR C rand.gCol dCol reg sorted padQ = vRule := rfl
  rw [hp2b_eqB, hvRule_eq] at hp2b_r2 hp2b_vw hp2b_P32 hp2b_ch31
  set p2bRes := (eval H (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts (Pf 30))).2 with hp2b_def
  set evs2b := ((evPre0 :: p1Res.2.2.2.2) ++ p2aRes.2.2.2) ++ p2bRes.2.2.2.2 with hevs2b_def
  have hevs2b_split : ((((evPre0 :: p1Res.2.2.2.2) ++ p2sRes.2.2.2) ++ p2cRes.2) ++ p2oRes.2) ++ p2bRes.2.2.2.2 = evs2b := by
    rw [hevs2b_def, ← hevs2a_eq]; simp only [List.append_assoc]
  have hp2o_tuple : (eval H (wAttemptPhase2aOpen pub C rand.gCol dCol reg sorted padQ (Pf 27))).2 = (Pf 30, p2oRes.2) := by
    rw [← hP27_eq, ← hp2o_def]; exact prod_eq_of_fst p2oRes _ hP30_eq
  have hp2b_tuple : p2bRes = (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule (Pf 30))) rand.salts,
      vRule (Pf 30), Pf 32, chalAt [] H pub B 31, p2bRes.2.2.2.2) :=
    prod5_eq p2bRes hp2b_r2 hp2b_vw hp2b_P32 hp2b_ch31
  have hstep2b : out =
      if RefusedRow31Sampler (chalAt [] H pub B 31) then .rejected evs2b aud
      else (eval H (wAttemptPhase3FullGen slicer gs pub coins sw checks C
        rand.gCol dCol reg sorted padQ rand.salts r0
        (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule (Pf 2))) rand.salts)
        (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule (Pf 30))) rand.salts)
        (c2Rule (Pf 2)) (vRule (Pf 30)) (Pf 32) evs2b aud)).2 := by
    rw [hstep2s, ite_eq_right hex, ite_eq_right he16, ite_eq_right hg3]
    have h := wAttemptFullGen_phase2b_step slicer gs pub H coins k sw checks C
      rand.gCol dCol reg sorted padQ rand.salts r0
      (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule (Pf 2))) rand.salts)
      (c2Rule (Pf 2)) (Pf 25) ((evPre0 :: p1Res.2.2.2.2) ++ p2sRes.2.2.2) aud
      (Pf 27) p2cRes.2 hp2c_tuple hec (Pf 30) p2oRes.2 hp2o_tuple
      (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule (Pf 30))) rand.salts)
      (vRule (Pf 30)) (Pf 32) (chalAt [] H pub B 31) p2bRes.2.2.2.2 hp2b_tuple
    dsimp only at h
    rw [hevs2b_split] at h
    exact h
  -- Check 8: Row31Sampler
  by_cases href : RefusedRow31Sampler (chalAt [] H pub B 31)
  · have hout_rej : out = .rejected evs2b aud := by
      rw [hstep2b, ite_eq_left href]
    exact Or.inl (rejected_branch_goal hout_rej D H (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl href)))))))))
  -- All Checks 1..8 passed: reach Phase 3
  refine Or.inr ⟨hm, hd, hpole, hex, he16, hg3, hec, href,
    evPre0, p1Res.2.2.2.2, p2aRes.2.2.2, p2bRes.2.2.2.2,
    rfl, by rw [hp1_def], by rw [hp2a_def], by rw [hp2b_def], ?_⟩
  rw [hstep2b, ite_eq_right href]

private theorem wAttemptFullGen_accepts_canonical
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Nat) :
    let rand := slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    let sw := chooseSourcePub x w hw
    let T := honestTrace x w hw.1
    let reg := honestReg x T
    let sched := reg.map HelperColumnW8.RLink.row
    let sorted := ActiveW10.schedRows sched
    let checks := PublicW12.publicChecks_of_wallet_w12
      sw.sp x w hw.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let padQ := HonestHelperW2.samplePad rand.padDraws
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let r0 := root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 c1w) rand.salts
    let c2Rule := c2RuleOfR rand.gCol reg sorted padQ
    let vRule := vRuleOfR C rand.gCol dCol reg sorted padQ
    let semRule := fun P => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C rand.gCol dCol reg sorted padQ checks
      (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts) P
    let openRule := fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
      (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
    let chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
    HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) →
    (href : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1) →
    ∀ (q : Fin 22 → Fin 262144),
      OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q →
      let c1D := HonestWordPacking.c1 c1w
      let c2D := HonestWordPacking.c2 (c2Rule (Pf 2))
      let vD := HonestFoldedPadded.foldedPadded (vRule (Pf 30))
      let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
      let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
      let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
      let pre := preC semRule r0 c1w c2Rule openRule vRule H pub
        (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2
      let sem := semC semRule r0 c1w c2Rule openRule vRule H pub
      let o := oC semRule r0 c1w c2Rule openRule vRule H pub
      let rhoV := chalVal (chalAt (S0 pre) H pub B 32)
      let data := dataOf (S0 pre) H pub B o semRule ⟨S0 pre, sem⟩ q
      let F := natVec data.f
      let U := uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)
      let pairs := pairsOf pre H pub F U B
      let p := PackedW10.result q r0 (semOf Pf semRule) (oOf Pf openRule)
        c1w (c2Rule (Pf 2)) (vRule (Pf 30)) rand.salts n0 n1 n2 pairs
      let pf := proofOf (storedOf pre H pub F U B) H pub (finalStep F U B)
      Accepts D H ⟨pub, pf, p.wire⟩ := by
  intro rand sw T reg sched sorted checks C dCol padQ c1w r0 c2Rule vRule semRule openRule B Pf lam chi
    hpole_pos href q hq33
  let E : LiteralByteProtocol.Extractor := fun _ _ => none
  have hqEx := queries_ok D E [] H pub B 40 (by omega) _
    (baseC_31 semRule r0 c1w c2Rule openRule vRule _) href
  have hq33_c : OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) =
      some (Classical.choose hqEx) := by
    rw [← take33_erased_eq D E [] H pub B]; exact Classical.choose_spec hqEx
  have hqq : q = Classical.choose hqEx := Option.some.inj (hq33.symm.trans hq33_c)
  subst hqq
  intro c1D c2D vD n0 n1 n2 pre sem o rhoV data F U pairs p pf
  let semRule_exp := fun P => HonestStoredRoots.setRoot
    (semRuleRawOfR AspisRR.RoundKS23.node H rand.salts
      sw.pubR sw.sp sw.hsem sw.pc C rand.gCol dCol reg sorted padQ checks P)
    (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts)
  let openRule_exp := fun P => HonestStoredRoots.setFoldedRoot
    (openRuleOfR AspisRR.RoundKS23.node H rand.salts C rand.gCol dCol reg sorted padQ P)
    (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts)
  have hsem_eq_exp : semRule = semRule_exp := funext fun _ => rfl
  have hopen_eq_exp : openRule = openRule_exp := funext fun _ => rfl
  let B_exp := baseRuleCausal semRule_exp r0 c1w c2Rule openRule_exp vRule
  have hB_exp : B = B_exp := by
    change baseRuleCausal semRule r0 c1w c2Rule openRule vRule =
      baseRuleCausal semRule_exp r0 c1w c2Rule openRule_exp vRule
    rw [hsem_eq_exp, hopen_eq_exp]
  have hpole_exp : HonestCopyHelper.OffPole
      (PayloadW10.unlift (chalVal (chalAt [] H pub B_exp 0)))
      (PayloadW10.unlift (chalVal (chalAt [] H pub B_exp 1)))
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) := by
    rw [← hB_exp]; exact hpole_pos
  have href_exp : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B_exp 31).1 := by
    rw [← hB_exp]; exact href
  exact accepts_of_explicit_congr D H pub r0 c1w c2Rule vRule rand.salts semRule semRule_exp
    openRule openRule_exp hsem_eq_exp hopen_eq_exp href href_exp
    (explicit_accept_ks23 x w hw pub htag hpubW H D rand
      hpole_exp href_exp)

private theorem wAttemptFullGen_phase3_spec
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Nat) :
    let k8 : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    let rand := slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    let sw := chooseSourcePub x w hw
    let T := honestTrace x w hw.1
    let reg := honestReg x T
    let sched := reg.map HelperColumnW8.RLink.row
    let sorted := ActiveW10.schedRows sched
    let checks := PublicW12.publicChecks_of_wallet_w12
      sw.sp x w hw.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let padQ := HonestHelperW2.samplePad rand.padDraws
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let r0 := root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 c1w) rand.salts
    let c2Rule := c2RuleOfR rand.gCol reg sorted padQ
    let vRule := vRuleOfR C rand.gCol dCol reg sorted padQ
    let semRule := fun P => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C rand.gCol dCol reg sorted padQ checks
      (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts) P
    let openRule := fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
      (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
    let chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
    ∀ (out : AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)
      (evPre : SEvent) (evsP1 evsP2a evsP2b : List SEvent),
      evPre = (eval H (prefixProg pub k rand.maskNonce)).2.2.2 →
      evsP1 = (eval H (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts)).2.2.2.2.2 →
      evsP2a = (eval H (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2))).2.2.2.2 →
      evsP2b = (eval H (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts (Pf 30))).2.2.2.2.2 →
      let evs2b := ((evPre :: evsP1) ++ evsP2a) ++ evsP2b
      let aud : CompleteV2.Attempt CompilationW15 :=
        ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
      ¬ RefusedMaskSampler ms coins k8 →
      ¬ RefusedDSampler ms coins k8 →
      ¬ RefusedPoleTest T lam chi →
      ¬ RefusedExtraMaskFullRank (Pf 25) →
      ¬ RefusedTraceGuardEarly16Gen gs (Pf 25) →
      ¬ RefusedRoundGuard3Gen gs (Pf 25) →
      ¬ RefusedEqualCirclePoints (Pf 27) →
      ¬ RefusedRow31Sampler (chalAt [] H pub B 31) →
      out = (eval H (wAttemptPhase3FullGen slicer gs pub coins sw checks C
        rand.gCol dCol reg sorted padQ rand.salts r0
        (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule (Pf 2))) rand.salts)
        (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule (Pf 30))) rand.salts)
        (c2Rule (Pf 2)) (vRule (Pf 30)) (Pf 32) evs2b aud)).2 →
      (∀ evs aud inp, out = .accepted evs aud inp → Accepts D H inp) ∧
      ((∃ evs aud, out = .rejected evs aud) ↔
        RefusedDisj11 ms gs T Pf lam chi (chalAt [] H pub B 31) coins k8) := by
  intro k8 rand sw T reg sched sorted checks C dCol padQ c1w r0 c2Rule vRule semRule openRule B Pf lam chi out
    evPre evsP1 evsP2a evsP2b hevPre hp1Evs hp2aEvs hp2bEvs evs2b aud hm hd hpole hex he16 hg3 hec href hout_p3
  -- Row 31 succeeded: extract unique `q` and reach Phase 3!
  let E : LiteralByteProtocol.Extractor := fun _ _ => none
  have hqEx := queries_ok D E [] H pub B 40 (by omega) _
    (baseC_31 semRule r0 c1w c2Rule openRule vRule _) href
  let q := Classical.choose hqEx
  have hq33 : OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q := by
    rw [← take33_erased_eq D E [] H pub B]; exact Classical.choose_spec hqEx
  have hrow32 : rowMsg [] B 32 (Pf 32) = .payload rhoMsg := by
    simp only [rowMsg, show (32 : Nat) ≠ 33 by decide, ↓reduceIte]
    exact baseRuleCausal_32 semRule r0 c1w c2Rule openRule vRule (Pf 32)
  have hrep32 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 32)))
      32 (OpeningRecordCodec.encodePayload .rho ()))).2.1 = chalAt [] H pub B 32 := by
    have h := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (Pf 32)
      32 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 32 (Pf 32))
      (OpeningRecordCodec.message (row := .rho) ())
      (by rw [hrow32]; rfl) _ (openRow_frame_bytes .rho _)
    rw [chalAt, msgAt]; exact h
  have hP33 : (Pf 32).ext (.payload rhoMsg) (chalAt [] H pub B 32) = Pf 33 := by
    rw [← hrow32]; exact prefix_succ_eq H pub B 32
  set res32 := (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 32)))
    32 (OpeningRecordCodec.encodePayload .rho ()))).2 with hres32_def
  have hp3step := phase3FullGen_eval_step slicer gs pub H coins sw checks C
    rand.gCol dCol reg sorted padQ rand.salts r0
    (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule (Pf 2))) rand.salts)
    (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule (Pf 30))) rand.salts)
    (c2Rule (Pf 2)) (vRule (Pf 30)) (Pf 32) evs2b aud
    (chalAt [] H pub B 32) res32.2 (prod_eq_of_fst res32 _ hrep32) (Pf 33) hP33 q hq33
  rcases hp3step with ⟨hp3_tg, hp3_g4, hp3_nd, hp3_acc⟩
  -- Check 9: TraceGuard
  by_cases htg : RefusedTraceGuardGen gs (Pf 33) q
  · have hout_rej : out = .rejected (evs2b ++ res32.2) aud := hout_p3.trans (hp3_tg htg)
    exact rejected_branch_goal hout_rej D H
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq33, htg⟩)))))))))
  -- Check 10: Guard4
  by_cases hg4 : RefusedGuard4Gen gs (Pf 33) q
  · have hout_rej : out = .rejected (evs2b ++ res32.2) aud := hout_p3.trans (hp3_g4 htg hg4)
    exact rejected_branch_goal hout_rej D H
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq33, hg4⟩))))))))))
  -- Check 11: NonDegenerateCheck
  by_cases hnd : RefusedNonDegenerateCheckGen gs (Pf 33) q
  · have hout_rej : out = .rejected (evs2b ++ res32.2) aud := hout_p3.trans (hp3_nd htg hg4 hnd)
    exact rejected_branch_goal hout_rej D H
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq33, hnd⟩))))))))))
  -- ALL 11 CHECKS PASSED: reuse `wAttempt_phase3_pre33`, `wAttempt_phase3_hrec`, and `explicit_accept_ks23`!
  let c1D := HonestWordPacking.c1 c1w
  let c2D := HonestWordPacking.c2 (c2Rule (Pf 2))
  let vD := HonestFoldedPadded.foldedPadded (vRule (Pf 30))
  let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
  let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
  let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
  let pre := preC semRule r0 c1w c2Rule openRule vRule H pub
    (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2
  let sem := semC semRule r0 c1w c2Rule openRule vRule H pub
  let o := oC semRule r0 c1w c2Rule openRule vRule H pub
  let rhoV := chalVal (chalAt (S0 pre) H pub B 32)
  let data := dataOf (S0 pre) H pub B o semRule ⟨S0 pre, sem⟩ q
  let F := natVec data.f
  let U := uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)
  let pairs := pairsOf pre H pub F U B
  let p := PackedW10.result q r0 (semOf Pf semRule) (oOf Pf openRule)
    c1w (c2Rule (Pf 2)) (vRule (Pf 30)) rand.salts n0 n1 n2 pairs
  let pf := proofOf (storedOf pre H pub F U B) H pub (finalStep F U B)
  let tr := LiteralTranscript.erasePrefix (prefixOf p.wire H pub (finalStep F U B) 40)
  have hevs2b_eq : evs2b = ((evPre :: evsP1) ++ evsP2a) ++ evsP2b := rfl
  obtain ⟨hpre_eq, hsemC_eq, ho_eq, hrhoV, hdata_eq⟩ :=
    wAttempt_phase3_pre33 slicer x w pub hw H coins k q
      evPre evsP1 evsP2a evsP2b res32.2 hevPre
      (by rw [hp1Evs]) (by rw [hp2aEvs]) (by rw [hp2bEvs]) (by rw [hres32_def])
  rw [← hevs2b_eq] at hpre_eq hsemC_eq ho_eq hdata_eq
  have hP34 : (Pf 33).ext (AspisR33.derived33 (S0 pre) (Pf 33))
      (chalAt (S0 pre) H pub (finalStep F U B) 33) =
      prefixOf (S0 pre) H pub (finalStep F U B) 34 :=
    prefix_34_S0 (S0 pre) H pub F U B
  obtain ⟨evs33, P40, evsFin, hres33, hfinRes, hrec⟩ :=
    wAttempt_phase3_hrec slicer x w pub hw H coins k q hq33
      evPre evsP1 evsP2a evsP2b res32.2 hevPre
      (by rw [hp1Evs]) (by rw [hp2aEvs]) (by rw [hp2bEvs]) (by rw [hres32_def])
  rw [← hevs2b_eq] at hrec
  have hout_acc : out = .accepted ((evs2b ++ res32.2) ++ evs33 ++ evsFin) aud ⟨pub, pf, p.wire⟩ :=
    hout_p3.trans (hp3_acc htg hg4 hnd pre sem o rhoV data hpre_eq hsemC_eq ho_eq hrhoV hdata_eq
      (chalAt (S0 pre) H pub (finalStep F U B) 33) evs33 hres33
      (prefixOf (S0 pre) H pub (finalStep F U B) 34) hP34 P40 evsFin hfinRes ⟨pub, pf, p.wire⟩ tr p hrec)
  have hAccW15 : Accepts D H ⟨pub, pf, p.wire⟩ :=
    wAttemptFullGen_accepts_canonical D slicer x w pub htag hpubW hw H coins k
      (Classical.not_not.mp hpole) href q hq33
  refine ⟨fun evs' aud' inp' hacc => ?_, ?_⟩
  · rw [hout_acc] at hacc
    cases hacc
    exact hAccW15
  · constructor
    · rintro ⟨evs', aud', hrej⟩
      rw [hout_acc] at hrej
      cases hrej
    · intro hdisj
      rcases hdisj with h | h | h | h | h | h | h | h | ⟨q', hq', h⟩ | ⟨q', hq', h⟩ | ⟨q', hq', h⟩
      · exact absurd h hm
      · exact absurd h hd
      · exact absurd h hpole
      · exact absurd h hex
      · exact absurd h he16
      · exact absurd h hg3
      · exact absurd h hec
      · exact absurd h href
      · have hqq : q' = q := Option.some.inj (hq'.symm.trans hq33); subst hqq; exact absurd h htg
      · have hqq : q' = q := Option.some.inj (hq'.symm.trans hq33); subst hqq; exact absurd h hg4
      · have hqq : q' = q := Option.some.inj (hq'.symm.trans hq33); subst hqq; exact absurd h hnd

theorem wAttemptFullGen_causal_spec
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Nat) :
    let k8 : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    let rand := slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    let sw := chooseSourcePub x w hw
    let T := honestTrace x w hw.1
    let reg := honestReg x T
    let sched := reg.map HelperColumnW8.RLink.row
    let sorted := ActiveW10.schedRows sched
    let checks := PublicW12.publicChecks_of_wallet_w12
      sw.sp x w hw.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let padQ := HonestHelperW2.samplePad rand.padDraws
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let r0 := root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 c1w) rand.salts
    let c2Rule := c2RuleOfR rand.gCol reg sorted padQ
    let vRule := vRuleOfR C rand.gCol dCol reg sorted padQ
    let semRule := fun P => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C rand.gCol dCol reg sorted padQ checks
      (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts) P
    let openRule := fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
      (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
    let chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
    let out := (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2
    (∀ evs aud inp, out = .accepted evs aud inp → Accepts D H inp) ∧
    (attemptRefusedFullGen slicer ms gs pub w coins H k ↔
      RefusedMaskSampler ms coins k8 ∨
      RefusedDSampler ms coins k8 ∨
      RefusedPoleTest T lam chi ∨
      RefusedExtraMaskFullRank (Pf 25) ∨
      RefusedTraceGuardEarly16Gen gs (Pf 25) ∨
      RefusedRoundGuard3Gen gs (Pf 25) ∨
      RefusedEqualCirclePoints (Pf 27) ∨
      RefusedRow31Sampler (chalAt [] H pub B 31) ∨
      (∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q ∧
        RefusedTraceGuardGen gs (Pf 33) q) ∨
      (∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q ∧
        RefusedGuard4Gen gs (Pf 33) q) ∨
      (∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q ∧
        RefusedNonDegenerateCheckGen gs (Pf 33) q)) := by
  have hiff := attemptRefusedFullGen_iff_exists slicer ms gs pub w coins H k
  rcases wAttemptFullGen_to_phase3 D slicer ms gs x w pub htag hpubW hw H coins k with
    ⟨h1, h2⟩ | ⟨hm, hd, hpole, hex, he16, hg3, hec, href, evPre, evsP1, evsP2a, evsP2b, hevPre, hp1Evs, hp2aEvs, hp2bEvs, hout_p3⟩
  · exact ⟨h1, hiff.trans h2⟩
  · have ⟨h1, h2⟩ := wAttemptFullGen_phase3_spec D slicer ms gs x w pub htag hpubW hw H coins k
      _ evPre evsP1 evsP2a evsP2b hevPre hp1Evs hp2aEvs hp2bEvs hm hd hpole hex he16 hg3 hec href hout_p3
    exact ⟨h1, hiff.trans h2⟩

theorem wAttemptFullGen_accepts
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Nat)
    (evs : List SEvent) (aud : CompleteV2.Attempt CompilationW15) (inp : Input)
    (hacc : (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2 =
      .accepted evs aud inp) :
    Accepts D H inp :=
  (wAttemptFullGen_causal_spec D slicer ms gs x w pub htag hpubW hw H coins k).1
    evs aud inp hacc

/-- Full `CompletenessWallet` for `honestEventsFullGen`, `byteOutputFull`, `auditW15`, `refusingW17`,
with NO acceptance hypothesis and NO new premise beyond the 3 Aeneas stdlib contracts. -/
theorem completeness_wallet_fullGen
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15) :
    CompletenessWallet D
      (honestEventsFullGen slicer ms gs)
      (byteOutputFull slicer)
      (auditW15 decodeAttempt)
      refusingW17 := by
  refine ⟨provider_properties_node_fullGen slicer ms gs decodeAttempt, ?_⟩
  intro x w pub htag hpubW hw H coins
  dsimp only
  intro hnotFail
  let runAttempt := wAttemptFullGen slicer ms gs pub w coins
  have hnotCap : ¬ ((auditW15 decodeAttempt
      (eval H (honestEventsFullGen slicer ms gs pub w coins)).2).length = 8 ∧
      (eval H (honestEventsFullGen slicer ms gs pub w coins)).2.result = none) := by
    intro hcap
    exact hnotFail (Or.inr (Or.inr (Or.inr hcap)))
  have hlenEq : (auditW15 decodeAttempt
      (eval H (honestEventsFullGen slicer ms gs pub w coins)).2).length =
      (eval H (retryLoopProg runAttempt attemptCap 0)).2.2.1.length := by
    rw [provider_audit_length_w15]
    simp only [honestEventsFullGen, eval_bind, eval, SRun.erase]
    exact retryLoopProg_count_eq H
      (fun evs => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length)
      (by simp [PVSim.Round23.attempts])
      (fun a b => by simp [PVSim.Round23.attempts, List.flatMap_append, List.filterMap_append, List.length_append])
      runAttempt
      (fun k => by
        have h := wAttemptFullGen_one_prefix slicer ms gs pub w coins H k
        dsimp only [runAttempt]
        cases hres : (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2 <;>
          simpa [hres] using h)
      attemptCap 0
  have hnotExh : ¬ ((eval H (retryLoopProg runAttempt 8 0)).2.2.1.length = 8 ∧
      (eval H (retryLoopProg runAttempt 8 0)).2.2.2 = none) := by
    intro ⟨hl, hn⟩
    exact hnotCap ⟨hlenEq.trans hl, by simpa [honestEventsFullGen, eval_bind, eval, runAttempt, attemptCap] using hn⟩
  obtain ⟨inp, hinp⟩ := retryLoopProg_some_of_not_exhausted H runAttempt hnotExh
  refine ⟨inp, ?_, ?_⟩
  · unfold Prove_h
    rw [hOut_fullGen slicer ms gs pub w coins H]
    simpa [honestEventsFullGen, eval_bind, eval, runAttempt, attemptCap] using hinp
  · obtain ⟨j, evs, a, _, _, hacc⟩ := retryLoopProg_some_origin H runAttempt 8 0 inp hinp
    exact wAttemptFullGen_accepts D slicer ms gs x w pub htag hpubW hw
      H coins j evs a inp hacc

end AspisRefine.HonestConcreteFullG32
end
