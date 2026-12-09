import AspisHonestConcreteReconstructW17

/-! W17, part 5g (2 December 2026):
Phase 3 causal spec (`phase3_spec`), full `wAttempt` causal equivalence (`wAttempt_causal_spec`),
and Goal 2 acceptance discharge (`wAttempt_accepts`) with NO acceptance hypothesis. -/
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

/-! ### 1. Helper lemmas for `semRuleOfRoot1` at row 0 and `dataOf` congruence -/

theorem semRuleOfRoot1_row0
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (pc : TerminalW7.PubCanon sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (checks : TerminalW10.PublicChecks sp)
    (r1 : State) (P : LiteralTranscript.Prefix) :
    semRuleOfRoot1 pubR sp hsem pc C gCol dCol reg sorted padQ checks r1 P ⟨0, by omega⟩ =
      ⟨.empty, by simp [SemanticRecordCodec.validRow]⟩ := by
  simp [semRuleOfRoot1, HonestStoredRoots.setRoot, PayloadW10.payloads]

theorem dataOf_congr (stored : Bytes) (H₁ H₂ : Bytes → State) (pub : LiteralTranscript.Public)
    (B₁ B₂ : Step) (o : SelectedOpeningData.Payloads)
    (semRule₁ semRule₂ : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (hPf : ∀ n ≤ 33, prefixOf stored H₁ pub B₁ n = prefixOf stored H₂ pub B₂ n)
    (hsem : ∀ i : Fin 25, semRule₁ (prefixOf stored H₁ pub B₁ i.val) i = semRule₂ (prefixOf stored H₁ pub B₁ i.val) i) :
    dataOf stored H₁ pub B₁ o semRule₁ p q = dataOf stored H₂ pub B₂ o semRule₂ p q := by
  have hchal : ∀ i < 33, chalAt stored H₁ pub B₁ i = chalAt stored H₂ pub B₂ i := by
    intro i hi
    have h1 := hPf (i + 1) (by omega)
    have hget : ∀ (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) (c : LiteralTranscript.Challenge),
        (P.ext m c).rounds.getLast? = some (m, c) := by
      intro P m c
      change (P.rounds ++ [(m, c)]).getLast? = some (m, c)
      simp
    have hlast := congrArg (fun P => P.rounds.getLast?) h1
    change ((prefixOf stored H₁ pub B₁ i).ext _ (chalAt stored H₁ pub B₁ i)).rounds.getLast? =
      ((prefixOf stored H₂ pub B₂ i).ext _ (chalAt stored H₂ pub B₂ i)).rounds.getLast? at hlast
    rw [hget, hget] at hlast
    exact congrArg (fun x : LiteralTranscript.Message × LiteralTranscript.Challenge => x.2) (Option.some.inj hlast)
  have hg : ∀ k < 33, g stored H₁ pub B₁ k = g stored H₂ pub B₂ k :=
    fun k hk => congrArg chalVal (hchal k hk)
  have hsemAt : semAt stored H₁ pub B₁ semRule₁ = semAt stored H₂ pub B₂ semRule₂ := by
    funext i
    show semRule₁ (prefixOf stored H₁ pub B₁ i.val) i = semRule₂ (prefixOf stored H₂ pub B₂ i.val) i
    rw [← hPf i.val (by have := i.isLt; omega)]
    exact hsem i
  have hch : (fun i : Fin 25 => chalVal (chalAt stored H₁ pub B₁ i.val)) =
      (fun i : Fin 25 => chalVal (chalAt stored H₂ pub B₂ i.val)) :=
    funext fun i => hg i.val (by have := i.isLt; omega)
  have hpairs : semPairs stored H₁ pub B₁ semRule₁ p q = semPairs stored H₂ pub B₂ semRule₂ p q := by
    show SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK (OraclePortStoredDecisionDraftC4.words p q).c2)
        (semAt stored H₁ pub B₁ semRule₁) (fun i => chalVal (chalAt stored H₁ pub B₁ i.val)) =
      SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK (OraclePortStoredDecisionDraftC4.words p q).c2)
        (semAt stored H₂ pub B₂ semRule₂) (fun i => chalVal (chalAt stored H₂ pub B₂ i.val))
    rw [hsemAt, hch]
  have hv : viewOf stored H₁ pub B₁ semRule₁ p q = viewOf stored H₂ pub B₂ semRule₂ p q :=
    viewAt_congr _ _ _ _ _ _ _ _ _ _ rfl hpairs (hg 25 (by omega)) (hg 26 (by omega))
  unfold dataOf
  rw [hv, hg 27 (by omega), hg 28 (by omega), hg 29 (by omega), hg 30 (by omega)]

theorem prefixProg_erase (pub : AspisRR.Public) (H : Bytes → State) (k : Nat) (nonce : State) :
    let preRes := (eval H (prefixProg pub k nonce)).2
    findAttemptIndex preRes.2.2.erase = some k ∧
    findStartRoot preRes.2.2.erase = none ∧
    (∀ tag pos, findLeaf tag pos preRes.2.2.erase = none) ∧
    (∀ row, findRowBytes row preRes.2.2.erase = none) ∧
    (∀ kv ∈ preRes.2.2.erase.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1) := by
  simp [prefixProg, eval_bind, eval, SEvent.erase, findAttemptIndex, findStartRoot, findLeaf,
    findRowBytes, eventReadsNode]

theorem baseRuleCausal_32 (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (P : LiteralTranscript.Prefix) :
    baseRuleCausal semRule r0 c1w c2Rule openRule vRule 32 P = .payload rhoMsg := rfl

theorem prod4_eq {α β γ δ : Type} (x : α × β × γ × δ) {a b c}
    (h1 : x.1 = a) (h2 : x.2.1 = b) (h3 : x.2.2.1 = c) :
    x = (a, b, c, x.2.2.2) := by
  rcases x with ⟨_, _, _, _⟩; cases h1; cases h2; cases h3; rfl

theorem prod5_eq {α β γ δ ε : Type} (x : α × β × γ × δ × ε) {a b c d}
    (h1 : x.1 = a) (h2 : x.2.1 = b) (h3 : x.2.2.1 = c) (h4 : x.2.2.2.1 = d) :
    x = (a, b, c, d, x.2.2.2.2) := by
  rcases x with ⟨_, _, _, _, _⟩; cases h1; cases h2; cases h3; cases h4; rfl

theorem wAttempt_valid_eq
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
    let evPre := (eval H (prefixProg pub k rand.maskNonce)).2.2.2
    (eval H (wAttempt slicer pub w coins k)).2 =
      (eval H (bind (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts) fun p1 =>
        let r0 := p1.1
        let P2 := p1.2.1
        let lam := p1.2.2.1
        let chi := p1.2.2.2.1
        let evs1 := evPre :: p1.2.2.2.2
        let aud : CompleteV2.Attempt CompilationW15 :=
          ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
        if ¬ HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) then
          Program.done (.rejected evs1 aud)
        else
          bind (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 P2) fun p2a =>
            let r1 := p2a.1
            let c2w := p2a.2.1
            let P30 := p2a.2.2.1
            let evs2a := evs1 ++ p2a.2.2.2
            bind (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts P30) fun p2b =>
              let r2 := p2b.1
              let vw := p2b.2.1
              let P32 := p2b.2.2.1
              let ch31 := p2b.2.2.2.1
              let evs2b := evs2a ++ p2b.2.2.2.2
              if CompleteV2Row8.Row31Refused ch31.1 then
                Program.done (.rejected evs2b aud)
              else
                wAttemptPhase3 slicer pub coins sw checks C rand.gCol dCol
                  reg sorted padQ rand.salts r0 r1 r2 c2w vw P32 evs2b aud)).2 := by
  intro rand sw T reg sched sorted checks C dCol padQ evPre
  have hvalid : pub.tag = 2 ∧ ∃ x', SemanticPublicWire.parsePublic pub.pubBytes = some x' ∧ WalletHonest20 x' w :=
    ⟨htag, x, hpubW, hw⟩
  unfold wAttempt
  rw [eval_bind_snd H _ _ (rfl : (eval H (prefixProg pub k rand.maskNonce)).2 = _)]
  dsimp only
  rw [dite_eq_left hvalid]
  have heq : Classical.choose hvalid.2 = x :=
    Option.some.inj ((Classical.choose_spec hvalid.2).1.symm.trans hpubW)
  have hgen : ∀ (x' : R0P.Public SemanticPublicWire.M31) (hw' : WalletHonest20 x' w),
      x' = x →
      let sw' := chooseSourcePub x' w hw'
      let T' := honestTrace x' w hw'.1
      let reg' := honestReg x' T'
      let sched' := reg'.map HelperColumnW8.RLink.row
      let sorted' := ActiveW10.schedRows sched'
      let checks' := PublicW12.publicChecks_of_wallet_w12
        sw'.sp x' w hw'.1 sw'.hpub sw'.pc sw'.hprov sw'.hfeeCanon
      let C' := rustMaskedTrace T' rand.m
      (eval H (bind (wAttemptPhase1 pub k sw' checks' C' rand.gCol dCol reg' sorted' padQ rand.salts) fun p1 =>
        let r0 := p1.1
        let P2 := p1.2.1
        let lam := p1.2.2.1
        let chi := p1.2.2.2.1
        let evs1 := evPre :: p1.2.2.2.2
        let aud : CompleteV2.Attempt CompilationW15 :=
          ⟨(x', w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
        if ¬ HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T') then
          Program.done (.rejected evs1 aud)
        else
          bind (wAttemptPhase2a pub k sw' checks' C' rand.gCol dCol reg' sorted' padQ rand.salts r0 P2) fun p2a =>
            let r1 := p2a.1
            let c2w := p2a.2.1
            let P30 := p2a.2.2.1
            let evs2a := evs1 ++ p2a.2.2.2
            bind (wAttemptPhase2b pub k C' rand.gCol dCol reg' sorted' padQ rand.salts P30) fun p2b =>
              let r2 := p2b.1
              let vw := p2b.2.1
              let P32 := p2b.2.2.1
              let ch31 := p2b.2.2.2.1
              let evs2b := evs2a ++ p2b.2.2.2.2
              if CompleteV2Row8.Row31Refused ch31.1 then
                Program.done (.rejected evs2b aud)
              else
                wAttemptPhase3 slicer pub coins sw' checks' C' rand.gCol dCol
                  reg' sorted' padQ rand.salts r0 r1 r2 c2w vw P32 evs2b aud)).2 =
      (eval H (bind (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts) fun p1 =>
        let r0 := p1.1
        let P2 := p1.2.1
        let lam := p1.2.2.1
        let chi := p1.2.2.2.1
        let evs1 := evPre :: p1.2.2.2.2
        let aud : CompleteV2.Attempt CompilationW15 :=
          ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
        if ¬ HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) then
          Program.done (.rejected evs1 aud)
        else
          bind (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 P2) fun p2a =>
            let r1 := p2a.1
            let c2w := p2a.2.1
            let P30 := p2a.2.2.1
            let evs2a := evs1 ++ p2a.2.2.2
            bind (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts P30) fun p2b =>
              let r2 := p2b.1
              let vw := p2b.2.1
              let P32 := p2b.2.2.1
              let ch31 := p2b.2.2.2.1
              let evs2b := evs2a ++ p2b.2.2.2.2
              if CompleteV2Row8.Row31Refused ch31.1 then
                Program.done (.rejected evs2b aud)
              else
                wAttemptPhase3 slicer pub coins sw checks C rand.gCol dCol
                  reg sorted padQ rand.salts r0 r1 r2 c2w vw P32 evs2b aud)).2 := by
    intro x' hw' hx'; subst hx'; rfl
  exact hgen (Classical.choose hvalid.2) (Classical.choose_spec hvalid.2).2 heq

theorem wAttempt_phase1_step
    (slicer : CoinSlicer)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Nat)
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
    (eval H (wAttempt slicer pub w coins k)).2 =
      if ¬ HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) then
        .rejected evs1 aud
      else
        (eval H (bind (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 P2) fun p2a =>
          let r1 := p2a.1
          let c2w := p2a.2.1
          let P30 := p2a.2.2.1
          let evs2a := evs1 ++ p2a.2.2.2
          bind (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts P30) fun p2b =>
            let r2 := p2b.1
            let vw := p2b.2.1
            let P32 := p2b.2.2.1
            let ch31 := p2b.2.2.2.1
            let evs2b := evs2a ++ p2b.2.2.2.2
            if CompleteV2Row8.Row31Refused ch31.1 then
              Program.done (.rejected evs2b aud)
            else
              wAttemptPhase3 slicer pub coins sw checks C rand.gCol dCol
                reg sorted padQ rand.salts r0 r1 r2 c2w vw P32 evs2b aud)).2 := by
  intro rand sw T reg sched sorted checks C dCol padQ evPre evs1 aud
  dsimp only [rand, sw, T, reg, sched, sorted, checks, C, dCol, padQ, evPre, evs1, aud]
  have hv := wAttempt_valid_eq slicer x w pub htag hpubW hw H coins k
  dsimp only at hv
  rw [hv]
  rw [eval_bind_snd H _ _ hp1]
  by_cases hpole : HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ (honestTrace x w hw.1))
  · simp only [hpole, not_true_eq_false, ↓reduceIte]
  · simp only [hpole, not_false_eq_true, ↓reduceIte, eval_done_w17]

theorem take33_erased_eq (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (B : Step) :
    AspisOneTx.take33 (erased D E stored H pub B 40) =
      AspisOneTx.take33 (LiteralTranscript.erasePrefix (prefixOf stored H pub B 33)) := by
  have htr : AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub (proofOf stored H pub B) 40 =
      prefixOf stored H pub B 40 :=
    transcript_eq D E stored H pub B 40
  have hpt := (prefix_take stored H pub B 33 40 (by omega)).symm
  have hst : (prefixOf stored H pub B 40).statement = (prefixOf stored H pub B 33).statement := by
    rw [prefix_statement, prefix_statement]
  have hr : ((prefixOf stored H pub B 40).rounds.map (fun mc => (LiteralTranscript.erase mc.1, mc.2))).take 33 =
      ((prefixOf stored H pub B 33).rounds.map (fun mc => (LiteralTranscript.erase mc.1, mc.2))).take 33 := by
    rw [← List.map_take, ← List.map_take, hpt, List.take_take, Nat.min_self]
  unfold erased AspisOneTx.take33 LiteralTranscript.erasePrefix
  dsimp only
  rw [htr, hst, hr]

theorem prefix_succ_33 (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (B : Step) :
    (prefixOf stored H pub B 33).ext (AspisR33.derived33 stored (prefixOf stored H pub B 33))
      (chalAt stored H pub B 33) = prefixOf stored H pub B 34 := rfl

theorem findAttemptIndex_append_some {xs ys : List PVSim.Round23.Event} {k : Nat}
    (hx : findAttemptIndex xs = some k) : findAttemptIndex (xs ++ ys) = some k := by
  induction xs with
  | nil => simp [findAttemptIndex] at hx
  | cons e tl ih =>
      cases e <;> simp [findAttemptIndex] at hx ⊢
      · exact hx
      all_goals exact ih hx

theorem reconstruct_of_phases
    (slicer : CoinSlicer) (pub : AspisRR.Public) (coins : Bytes)
    (evPre : SEvent) (evsP1 evsP2a evsP2b evs32 evs33 evsFin : List SEvent)
    (k : Nat) (r0 : State) (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (vw : LiteralTranscript.VWord) (sem : SemanticPrefixCodec.Full)
    (hsem0 : sem ⟨0, by omega⟩ = ⟨.empty, by simp [SemanticRecordCodec.validRow]⟩)
    (o : SelectedOpeningData.Payloads) (pairs : Fin 6 → HonestCertificate.Pair)
    (q : Fin 22 → Fin 262144)
    (hpre_k : findAttemptIndex evPre.erase = some k)
    (hpre_noStart : findStartRoot evPre.erase = none)
    (hpre_noLeaf : ∀ tag pos, findLeaf tag pos evPre.erase = none)
    (hpre_noRow : ∀ row, findRowBytes row evPre.erase = none)
    (hp1_start : findStartRoot (evsP1.flatMap SEvent.erase) = some r0)
    (hp1_leaf0 : ∀ pos < 2 ^ 18, findLeaf 0x71 pos (evsP1.flatMap SEvent.erase) = some (encodeC1 (HonestWordPacking.c1 c1w pos)))
    (hp1_leaf0_other : ∀ tag ≠ (0x71 : Fin 256), ∀ pos, findLeaf tag pos (evsP1.flatMap SEvent.erase) = none)
    (hp1_row1 : findRowBytes 1 (evsP1.flatMap SEvent.erase) = some (SemanticRecordCodec.encode (sem ⟨1, by omega⟩)))
    (hp1_rowge2 : ∀ row ≥ 2, findRowBytes row (evsP1.flatMap SEvent.erase) = none)
    (hp2a_leaf1 : ∀ pos < 2 ^ 18, findLeaf 0xf1 pos (evsP2a.flatMap SEvent.erase) = some (encodeC2 (HonestWordPacking.c2 c2w pos)))
    (hp2a_leaf1_other : ∀ tag ≠ (0xf1 : Fin 256), ∀ pos, findLeaf tag pos (evsP2a.flatMap SEvent.erase) = none)
    (hp2a_sem : ∀ row (hrow : row < 25), 2 ≤ row →
      findRowBytes row (evsP2a.flatMap SEvent.erase) = some (SemanticRecordCodec.encode (sem ⟨row, hrow⟩)))
    (hp2a_r25 : findRowBytes 25 (evsP2a.flatMap SEvent.erase) = some (CircleRecordCodec.message o.row25 : Bytes))
    (hp2a_r26 : findRowBytes 26 (evsP2a.flatMap SEvent.erase) = some (CircleRecordCodec.message o.row26 : Bytes))
    (hp2a_r27 : findRowBytes 27 (evsP2a.flatMap SEvent.erase) = some (OpeningRecordCodec.message o.row27 : Bytes))
    (hp2a_r28 : findRowBytes 28 (evsP2a.flatMap SEvent.erase) = some (OpeningRecordCodec.message o.row28 : Bytes))
    (hp2a_r29 : findRowBytes 29 (evsP2a.flatMap SEvent.erase) = some (OpeningRecordCodec.message o.row29 : Bytes))
    (hp2a_rowge30 : ∀ row ≥ 30, findRowBytes row (evsP2a.flatMap SEvent.erase) = none)
    (hp2b_leaf2 : ∀ pos < 2 ^ 18, findLeaf 0x72 pos (evsP2b.flatMap SEvent.erase) = some (encodeFolded (HonestFoldedPadded.foldedPadded vw pos)))
    (hp2b_r30 : findRowBytes 30 (evsP2b.flatMap SEvent.erase) = some (OpeningRecordCodec.message o.row30 : Bytes))
    (hp2b_r31 : findRowBytes 31 (evsP2b.flatMap SEvent.erase) = some (OpeningRecordCodec.message o.row31 : Bytes))
    (hp2b_rowge32 : ∀ row ≥ 32, findRowBytes row (evsP2b.flatMap SEvent.erase) = none)
    (hr32_none : ∀ b : Fin 6, findRowBytes (34 + b.val) (evs32.flatMap SEvent.erase) = none)
    (hr33_none : ∀ b : Fin 6, findRowBytes (34 + b.val) (evs33.flatMap SEvent.erase) = none)
    (hfin_hit : ∀ b : Fin 6, findRowBytes (34 + b.val) (evsFin.flatMap SEvent.erase) =
      some (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload (pairs b).1 (pairs b).2)
        (AspisR33.claimsPayload_length (pairs b).1 (pairs b).2) : Bytes))
    (evsAll : List SEvent)
    (hevsAll : evsAll = ((((evPre :: evsP1) ++ evsP2a) ++ evsP2b) ++ evs32) ++ evs33 ++ evsFin)
    (hq : OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (prefixOf [] (oracleOfEvents AspisRR.RoundKS23.node pub (evsAll.flatMap SEvent.erase)) pub
        (fun i _ =>
          if h25 : i < 25 then HonestSemanticReader.rowMessage sem r0 c1w c2w ⟨i, h25⟩
          else if i = 25 then .payload (CircleRecordCodec.message o.row25)
          else if i = 26 then .payload (CircleRecordCodec.message o.row26)
          else if i = 27 then .payload (OpeningRecordCodec.message o.row27)
          else if i = 28 then .payload (OpeningRecordCodec.message o.row28)
          else if i = 29 then .payload (OpeningRecordCodec.message o.row29)
          else if i = 30 then .second (OpeningRecordCodec.message o.row30) vw
          else if i = 31 then .payload (OpeningRecordCodec.message o.row31)
          else if i = 32 then .payload rhoMsg
          else if i = 33 then .payload rhoMsg
          else if h40 : i < 40 then
            let pr := pairs ⟨i - 34, by omega⟩
            AspisR33.claimsMessage pr.1 pr.2
          else .payload rhoMsg) 33))) = some q)
    (n0' : Fin (32 * 296) → Fin 256) (n1' : Fin (32 * 296) → Fin 256) (n2' : Fin (32 * 254) → Fin 256)
    (hn0 : merkleN0 AspisRR.RoundKS23.node (oracleOfEvents AspisRR.RoundKS23.node pub (evsAll.flatMap SEvent.erase))
      (HonestWordPacking.c1 c1w) (HonestWordPacking.c2 c2w) (HonestFoldedPadded.foldedPadded vw)
      (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).salts q = n0')
    (hn1 : merkleN1 AspisRR.RoundKS23.node (oracleOfEvents AspisRR.RoundKS23.node pub (evsAll.flatMap SEvent.erase))
      (HonestWordPacking.c1 c1w) (HonestWordPacking.c2 c2w) (HonestFoldedPadded.foldedPadded vw)
      (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).salts q = n1')
    (hn2 : merkleN2 AspisRR.RoundKS23.node (oracleOfEvents AspisRR.RoundKS23.node pub (evsAll.flatMap SEvent.erase))
      (HonestWordPacking.c1 c1w) (HonestWordPacking.c2 c2w) (HonestFoldedPadded.foldedPadded vw)
      (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).salts q = n2')
    (pf : Nat → LiteralTranscript.Message)
    (hpf : (fun i =>
      if h25 : i < 25 then HonestSemanticReader.rowMessage sem r0 c1w c2w ⟨i, h25⟩
      else if i = 25 then .payload (CircleRecordCodec.message o.row25)
      else if i = 26 then .payload (CircleRecordCodec.message o.row26)
      else if i = 27 then .payload (OpeningRecordCodec.message o.row27)
      else if i = 28 then .payload (OpeningRecordCodec.message o.row28)
      else if i = 29 then .payload (OpeningRecordCodec.message o.row29)
      else if i = 30 then .second (OpeningRecordCodec.message o.row30) vw
      else if i = 31 then .payload (OpeningRecordCodec.message o.row31)
      else if i = 32 then .payload rhoMsg
      else if i = 33 then .payload rhoMsg
      else if h40 : i < 40 then
        let pr := pairs ⟨i - 34, by omega⟩
        AspisR33.claimsMessage pr.1 pr.2
      else .payload rhoMsg) = pf)
    (p_in : _)
    (hp_in : PackedW10.result q r0 sem o c1w c2w vw
      (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).salts n0' n1' n2' pairs = p_in)
    (P40 : LiteralTranscript.Prefix)
    (hP40 : prefixOf p_in.wire
        (oracleOfEvents AspisRR.RoundKS23.node pub (evsAll.flatMap SEvent.erase)) pub
        (fun i _ =>
          if h25 : i < 25 then HonestSemanticReader.rowMessage sem r0 c1w c2w ⟨i, h25⟩
          else if i = 25 then .payload (CircleRecordCodec.message o.row25)
          else if i = 26 then .payload (CircleRecordCodec.message o.row26)
          else if i = 27 then .payload (OpeningRecordCodec.message o.row27)
          else if i = 28 then .payload (OpeningRecordCodec.message o.row28)
          else if i = 29 then .payload (OpeningRecordCodec.message o.row29)
          else if i = 30 then .second (OpeningRecordCodec.message o.row30) vw
          else if i = 31 then .payload (OpeningRecordCodec.message o.row31)
          else if i = 32 then .payload rhoMsg
          else if i = 33 then .payload rhoMsg
          else if h40 : i < 40 then
            let pr := pairs ⟨i - 34, by omega⟩
            AspisR33.claimsMessage pr.1 pr.2
          else .payload rhoMsg) 40 = P40) :
    reconstructInputW17 slicer pub coins (evsAll.flatMap SEvent.erase) =
      some (⟨pub, pf, p_in.wire⟩, LiteralTranscript.erasePrefix P40, p_in, q) := by
  have hev : evsAll.flatMap SEvent.erase =
      (((((evPre.erase ++ evsP1.flatMap SEvent.erase) ++ evsP2a.flatMap SEvent.erase) ++
        evsP2b.flatMap SEvent.erase) ++ evs32.flatMap SEvent.erase) ++
        evs33.flatMap SEvent.erase) ++ evsFin.flatMap SEvent.erase := by
    rw [hevsAll]; simp only [List.flatMap_append, List.flatMap_cons]
  have h := reconstructInputW17_eq slicer pub coins (evsAll.flatMap SEvent.erase)
    k (by
      rw [hev]
      apply findAttemptIndex_append_some; apply findAttemptIndex_append_some
      apply findAttemptIndex_append_some; apply findAttemptIndex_append_some
      apply findAttemptIndex_append_some; apply findAttemptIndex_append_some
      exact hpre_k)
    r0 (by
      rw [hev]
      apply findStartRoot_append_some; apply findStartRoot_append_some
      apply findStartRoot_append_some; apply findStartRoot_append_some
      apply findStartRoot_append_some
      rw [findStartRoot_append_none _ _ hpre_noStart]; exact hp1_start)
    c1w c2w vw sem hsem0 o pairs
    (fun pos hpos => by
      rw [hev]
      apply findLeaf_append_left; apply findLeaf_append_left
      apply findLeaf_append_left; apply findLeaf_append_left
      apply findLeaf_append_left
      rw [findLeaf_append_right _ _ _ _ (hpre_noLeaf 0x71 pos)]; exact hp1_leaf0 pos hpos)
    (fun pos hpos => by
      rw [hev]
      apply findLeaf_append_left; apply findLeaf_append_left
      apply findLeaf_append_left; apply findLeaf_append_left
      rw [findLeaf_append_right _ _ _ _ (by
        rw [findLeaf_append_right _ _ _ _ (hpre_noLeaf 0xf1 pos)]
        exact hp1_leaf0_other 0xf1 (by decide) pos)]
      exact hp2a_leaf1 pos hpos)
    (fun pos hpos => by
      rw [hev]
      apply findLeaf_append_left; apply findLeaf_append_left; apply findLeaf_append_left
      rw [findLeaf_append_right _ _ _ _ (by
        rw [findLeaf_append_right _ _ _ _ (by
          rw [findLeaf_append_right _ _ _ _ (hpre_noLeaf 0x72 pos)]
          exact hp1_leaf0_other 0x72 (by decide) pos)]
        exact hp2a_leaf1_other 0x72 (by decide) pos)]
      exact hp2b_leaf2 pos hpos)
    (fun row hrow h1 => by
      rw [hev]
      apply findRowBytes_append_some; apply findRowBytes_append_some
      apply findRowBytes_append_some; apply findRowBytes_append_some
      by_cases hr1 : row = 1
      · subst hr1
        apply findRowBytes_append_some
        rw [findRowBytes_append_none' _ _ _ (hpre_noRow 1)]; exact hp1_row1
      · rw [findRowBytes_append_none' _ _ _ (by
          rw [findRowBytes_append_none' _ _ _ (hpre_noRow row)]
          exact hp1_rowge2 row (by omega))]
        exact hp2a_sem row hrow (by omega))
    (by
      rw [hev]
      apply findRowBytes_append_some; apply findRowBytes_append_some
      apply findRowBytes_append_some; apply findRowBytes_append_some
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (hpre_noRow 25)]; exact hp1_rowge2 25 (by omega))]
      exact hp2a_r25)
    (by
      rw [hev]
      apply findRowBytes_append_some; apply findRowBytes_append_some
      apply findRowBytes_append_some; apply findRowBytes_append_some
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (hpre_noRow 26)]; exact hp1_rowge2 26 (by omega))]
      exact hp2a_r26)
    (by
      rw [hev]
      apply findRowBytes_append_some; apply findRowBytes_append_some
      apply findRowBytes_append_some; apply findRowBytes_append_some
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (hpre_noRow 27)]; exact hp1_rowge2 27 (by omega))]
      exact hp2a_r27)
    (by
      rw [hev]
      apply findRowBytes_append_some; apply findRowBytes_append_some
      apply findRowBytes_append_some; apply findRowBytes_append_some
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (hpre_noRow 28)]; exact hp1_rowge2 28 (by omega))]
      exact hp2a_r28)
    (by
      rw [hev]
      apply findRowBytes_append_some; apply findRowBytes_append_some
      apply findRowBytes_append_some; apply findRowBytes_append_some
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (hpre_noRow 29)]; exact hp1_rowge2 29 (by omega))]
      exact hp2a_r29)
    (by
      rw [hev]
      apply findRowBytes_append_some; apply findRowBytes_append_some; apply findRowBytes_append_some
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (by
          rw [findRowBytes_append_none' _ _ _ (hpre_noRow 30)]; exact hp1_rowge2 30 (by omega))]
        exact hp2a_rowge30 30 (by omega))]
      exact hp2b_r30)
    (by
      rw [hev]
      apply findRowBytes_append_some; apply findRowBytes_append_some; apply findRowBytes_append_some
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (by
          rw [findRowBytes_append_none' _ _ _ (hpre_noRow 31)]; exact hp1_rowge2 31 (by omega))]
        exact hp2a_rowge30 31 (by omega))]
      exact hp2b_r31)
    (fun b => by
      rw [hev]
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (by
          rw [findRowBytes_append_none' _ _ _ (by
            rw [findRowBytes_append_none' _ _ _ (by
              rw [findRowBytes_append_none' _ _ _ (by
                rw [findRowBytes_append_none' _ _ _ (hpre_noRow (34 + b.val))]
                exact hp1_rowge2 (34 + b.val) (by omega))]
              exact hp2a_rowge30 (34 + b.val) (by omega))]
            exact hp2b_rowge32 (34 + b.val) (by omega))]
          exact hr32_none b)]
        exact hr33_none b)]
      exact hfin_hit b)
    q hq
  dsimp only at h
  rw [hn0, hn1, hn2, hp_in, hP40, hpf] at h
  exact h

theorem wAttempt_phase2_step
    (slicer : CoinSlicer)
    (pub : AspisRR.Public) (H : Bytes → State) (coins : Bytes) (k : Nat)
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix) (evs1 : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15)
    (r1 : State) (c2w : LiteralTranscript.C2Word) (P30 : LiteralTranscript.Prefix) (evsP2a : List SEvent)
    (hp2a : (eval H (wAttemptPhase2a pub k sw checks C gCol dCol reg sorted padQ salts r0 P2)).2 =
      (r1, c2w, P30, evsP2a))
    (r2 : State) (vw : LiteralTranscript.VWord) (P32 : LiteralTranscript.Prefix)
    (ch31 : LiteralTranscript.Challenge) (evsP2b : List SEvent)
    (hp2b : (eval H (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30)).2 =
      (r2, vw, P32, ch31, evsP2b)) :
    (eval H (bind (wAttemptPhase2a pub k sw checks C gCol dCol reg sorted padQ salts r0 P2) fun p2a =>
      let r1' := p2a.1
      let c2w' := p2a.2.1
      let P30' := p2a.2.2.1
      let evs2a := evs1 ++ p2a.2.2.2
      bind (wAttemptPhase2b pub k C gCol dCol reg sorted padQ salts P30') fun p2b =>
        let r2' := p2b.1
        let vw' := p2b.2.1
        let P32' := p2b.2.2.1
        let ch31' := p2b.2.2.2.1
        let evs2b := evs2a ++ p2b.2.2.2.2
        if CompleteV2Row8.Row31Refused ch31'.1 then
          Program.done (.rejected evs2b aud)
        else
          wAttemptPhase3 slicer pub coins sw checks C gCol dCol
            reg sorted padQ salts r0 r1' r2' c2w' vw' P32' evs2b aud)).2 =
      if CompleteV2Row8.Row31Refused ch31.1 then
        .rejected ((evs1 ++ evsP2a) ++ evsP2b) aud
      else
        (eval H (wAttemptPhase3 slicer pub coins sw checks C gCol dCol
          reg sorted padQ salts r0 r1 r2 c2w vw P32 ((evs1 ++ evsP2a) ++ evsP2b) aud)).2 := by
  rw [eval_bind_snd H _ _ hp2a]
  rw [eval_bind_snd H _ _ hp2b]
  by_cases href : CompleteV2Row8.Row31Refused ch31.1
  · simp only [href, ↓reduceIte, eval_done_w17]
  · simp only [href, ↓reduceIte]

theorem accepted_inp_eq {evs₁ evs₂ : List SEvent} {a₁ a₂ : CompleteV2.Attempt CompilationW15}
    {i₁ i₂ : Input} (h : AttemptOut.accepted evs₁ a₁ i₁ = AttemptOut.accepted evs₂ a₂ i₂) :
    i₁ = i₂ := by
  cases h; rfl

theorem accepts_of_explicit_congr (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pub : AspisRR.Public)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (salts : Nat → Nat → State)
    (semRule₁ semRule₂ : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (openRule₁ openRule₂ : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (hsem : semRule₁ = semRule₂) (hopen : openRule₁ = openRule₂)
    (href₁ : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub (baseRuleCausal semRule₁ r0 c1w c2Rule openRule₁ vRule) 31).1)
    (href₂ : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub (baseRuleCausal semRule₂ r0 c1w c2Rule openRule₂ vRule) 31).1)
    (hacc :
      let B := baseRuleCausal semRule₂ r0 c1w c2Rule openRule₂ vRule
      let Pf := prefixOf [] H pub B
      let E : LiteralByteProtocol.Extractor := fun _ _ => none
      let q := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
        (baseC_31 semRule₂ r0 c1w c2Rule openRule₂ vRule _) href₂)
      let c1D := HonestWordPacking.c1 c1w
      let c2D := HonestWordPacking.c2 (c2Rule (Pf 2))
      let vD := HonestFoldedPadded.foldedPadded (vRule (Pf 30))
      let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD salts q
      let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD salts q
      let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD salts q
      let pre := preC semRule₂ r0 c1w c2Rule openRule₂ vRule H pub
        (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2
      let sem := semC semRule₂ r0 c1w c2Rule openRule₂ vRule H pub
      let o := oC semRule₂ r0 c1w c2Rule openRule₂ vRule H pub
      let rhoV := chalVal (chalAt (S0 pre) H pub B 32)
      let data := dataOf (S0 pre) H pub B o semRule₂ ⟨S0 pre, sem⟩ q
      let F := natVec data.f
      let U := uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)
      let pairs := pairsOf pre H pub F U B
      let p := PackedW10.result q r0 (semOf Pf semRule₂) (oOf Pf openRule₂)
        c1w (c2Rule (Pf 2)) (vRule (Pf 30)) salts n0 n1 n2 pairs
      let pf := proofOf (storedOf pre H pub F U B) H pub (finalStep F U B)
      Accepts D H ⟨pub, pf, p.wire⟩) :
    let B := baseRuleCausal semRule₁ r0 c1w c2Rule openRule₁ vRule
    let Pf := prefixOf [] H pub B
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 semRule₁ r0 c1w c2Rule openRule₁ vRule _) href₁)
    let c1D := HonestWordPacking.c1 c1w
    let c2D := HonestWordPacking.c2 (c2Rule (Pf 2))
    let vD := HonestFoldedPadded.foldedPadded (vRule (Pf 30))
    let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD salts q
    let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD salts q
    let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD salts q
    let pre := preC semRule₁ r0 c1w c2Rule openRule₁ vRule H pub
      (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2
    let sem := semC semRule₁ r0 c1w c2Rule openRule₁ vRule H pub
    let o := oC semRule₁ r0 c1w c2Rule openRule₁ vRule H pub
    let rhoV := chalVal (chalAt (S0 pre) H pub B 32)
    let data := dataOf (S0 pre) H pub B o semRule₁ ⟨S0 pre, sem⟩ q
    let F := natVec data.f
    let U := uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)
    let pairs := pairsOf pre H pub F U B
    let p := PackedW10.result q r0 (semOf Pf semRule₁) (oOf Pf openRule₁)
      c1w (c2Rule (Pf 2)) (vRule (Pf 30)) salts n0 n1 n2 pairs
    let pf := proofOf (storedOf pre H pub F U B) H pub (finalStep F U B)
    Accepts D H ⟨pub, pf, p.wire⟩ := by
  subst hsem; subst hopen; exact hacc

theorem wAttemptPhase3_eval_step
    (slicer : CoinSlicer)
    (pub : AspisRR.Public) (H : Bytes → State) (coins : Bytes)
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 r1 r2 : State) (c2w : LiteralTranscript.C2Word) (vw : LiteralTranscript.VWord)
    (P32 : LiteralTranscript.Prefix) (evs2b : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15)
    (rep32 : LiteralTranscript.Challenge) (evs32 : List SEvent)
    (h32 : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P32))
      32 (OpeningRecordCodec.encodePayload .rho ()))).2 = (rep32, evs32))
    (P33 : LiteralTranscript.Prefix) (hP33 : P32.ext (.payload rhoMsg) rep32 = P33)
    (q : Fin 22 → Fin 262144)
    (hq33 : OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix P33)) = some q)
    (pre : Bytes) (sem : List Bytes) (o : SelectedOpeningData.Payloads)
    (rhoV : EW) {data}
    (hpre :
      let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
      let c1D := HonestWordPacking.c1 c1w
      let c2D := HonestWordPacking.c2 c2w
      let vD := HonestFoldedPadded.foldedPadded vw
      let c2Rule := c2RuleOfR gCol reg sorted padQ
      let vRule := vRuleOfR C gCol dCol reg sorted padQ
      let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc C gCol dCol reg sorted padQ checks r1
      let openR := openRuleOfRoot2 C gCol dCol reg sorted padQ r2
      let H_ev := oracleOfEvents AspisRR.RoundKS23.node pub ((evs2b ++ evs32).flatMap SEvent.erase)
      let n0 := merkleN0 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
      let n1 := merkleN1 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
      let n2 := merkleN2 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
      preC semR r0 c1w c2Rule openR vRule H_ev pub (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2 = pre)
    (hsem :
      let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
      let c2Rule := c2RuleOfR gCol reg sorted padQ
      let vRule := vRuleOfR C gCol dCol reg sorted padQ
      let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc C gCol dCol reg sorted padQ checks r1
      let openR := openRuleOfRoot2 C gCol dCol reg sorted padQ r2
      let H_ev := oracleOfEvents AspisRR.RoundKS23.node pub ((evs2b ++ evs32).flatMap SEvent.erase)
      semC semR r0 c1w c2Rule openR vRule H_ev pub = sem)
    (ho :
      let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
      let c2Rule := c2RuleOfR gCol reg sorted padQ
      let vRule := vRuleOfR C gCol dCol reg sorted padQ
      let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc C gCol dCol reg sorted padQ checks r1
      let openR := openRuleOfRoot2 C gCol dCol reg sorted padQ r2
      let H_ev := oracleOfEvents AspisRR.RoundKS23.node pub ((evs2b ++ evs32).flatMap SEvent.erase)
      oC semR r0 c1w c2Rule openR vRule H_ev pub = o)
    (hrho : chalVal rep32 = rhoV)
    (hdata :
      let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
      let c2Rule := c2RuleOfR gCol reg sorted padQ
      let vRule := vRuleOfR C gCol dCol reg sorted padQ
      let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc C gCol dCol reg sorted padQ checks r1
      let openR := openRuleOfRoot2 C gCol dCol reg sorted padQ r2
      let B_ev := baseRuleCausal semR r0 c1w c2Rule openR vRule
      let H_ev := oracleOfEvents AspisRR.RoundKS23.node pub ((evs2b ++ evs32).flatMap SEvent.erase)
      dataOf (S0 pre) H_ev pub B_ev o semR ⟨S0 pre, sem⟩ q = data)
    (rep33 : LiteralTranscript.Challenge) (evs33 : List SEvent)
    (h33 :
      let ab := (AspisR33.read33 (S0 pre) P33).getD (0, 0)
      (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P33))
        33 (AspisR33.claimsPayload ab.1 ab.2))).2 = (rep33, evs33))
    (P34 : LiteralTranscript.Prefix) (hP34 : P33.ext (AspisR33.derived33 (S0 pre) P33) rep33 = P34)
    (P40 : LiteralTranscript.Prefix) (evsFin : List SEvent)
    (hfin : (eval H (finalRowsProg pub (natVec data.f)
      (uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)) 34 6 P34)).2 = (P40, evsFin))
    (inp : Input) (tr : RawCutTranscriptRun.ErasedPrefix) (p : Parsed)
    (hrec : reconstructInputW17 slicer pub coins (((evs2b ++ evs32) ++ evs33 ++ evsFin).flatMap SEvent.erase) =
      some (inp, tr, p, q)) :
    (eval H (wAttemptPhase3 slicer pub coins sw checks C gCol dCol
      reg sorted padQ salts r0 r1 r2 c2w vw P32 evs2b aud)).2 =
      if quickGuardsW17 tr p q then
        .accepted ((evs2b ++ evs32) ++ evs33 ++ evsFin) aud inp
      else
        .rejected ((evs2b ++ evs32) ++ evs33 ++ evsFin) aud := by
  unfold wAttemptPhase3
  rw [eval_bind_snd H _ _ h32]
  dsimp only
  rw [hP33, hq33]
  dsimp only
  rw [hpre, hsem, ho, hrho, hdata]
  rw [eval_bind_snd H _ _ h33]
  dsimp only
  rw [hP34]
  rw [eval_bind_snd H _ _ hfin]
  dsimp only
  rw [hrec]
  dsimp only
  by_cases hqg : quickGuardsW17 tr p q = true
  · rw [ite_eq_left hqg, ite_eq_left hqg, eval_done_w17]
  · rw [ite_eq_right hqg, ite_eq_right hqg, eval_done_w17]

theorem msgAt_rec_eq_proofOf
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (pre : Bytes) (sem : List Bytes) (hpreLen : pre.length = 55431) (hparsePre : HonestParse pre sem)
    (F : ℕ → EW) (U : KQ → ℕ → EW) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let c2w := c2Rule (Pf 2)
    let vw := vRule (Pf 30)
    let pairs := pairsOf pre H pub F U B
    (fun i =>
      if h25 : i < 25 then HonestSemanticReader.rowMessage (semOf Pf semRule) r0 c1w c2w ⟨i, h25⟩
      else if i = 25 then .payload (CircleRecordCodec.message (oOf Pf openRule).row25)
      else if i = 26 then .payload (CircleRecordCodec.message (oOf Pf openRule).row26)
      else if i = 27 then .payload (OpeningRecordCodec.message (oOf Pf openRule).row27)
      else if i = 28 then .payload (OpeningRecordCodec.message (oOf Pf openRule).row28)
      else if i = 29 then .payload (OpeningRecordCodec.message (oOf Pf openRule).row29)
      else if i = 30 then .second (OpeningRecordCodec.message (oOf Pf openRule).row30) vw
      else if i = 31 then .payload (OpeningRecordCodec.message (oOf Pf openRule).row31)
      else if i = 32 then .payload rhoMsg
      else if i = 33 then .payload rhoMsg
      else if h40 : i < 40 then
        let pr := pairs ⟨i - 34, by omega⟩
        AspisR33.claimsMessage pr.1 pr.2
      else .payload rhoMsg) =
      proofOf (storedOf pre H pub F U B) H pub (finalStep F U B) := by
  intro B Pf c2w vw pairs
  have hPf_stored : ∀ n, prefixOf (storedOf pre H pub F U B) H pub (finalStep F U B) n =
      prefixOf (S0 pre) H pub (finalStep F U B) n :=
    prefix_storedOf pre sem hpreLen hparsePre H pub F U B
  funext i
  unfold proofOf
  rw [hPf_stored i]
  by_cases h25 : i < 25
  · have hPi : prefixOf (S0 pre) H pub (finalStep F U B) i = Pf i := by
      rw [← prefixOf_step_congr (S0 pre) H pub B (finalStep F U B) i (fun j hj _ => by
        simp only [finalStep, show ¬ (34 ≤ j ∧ j < 40) by omega, ↓reduceIte])]
      exact prefix_free (S0 pre) [] H pub B i (by omega)
    rw [hPi]
    simp only [dite_eq_left h25, finalStep, show ¬ (34 ≤ i ∧ i < 40) by omega, ↓reduceIte,
      B, baseRuleCausal, HonestSemanticReader.rowMessage, HonestSemanticReader.message, semOf]
    by_cases h0 : i = 0
    · subst h0; rfl
    · by_cases h2 : i = 2
      · subst h2; rfl
      · simp only [h0, h2, ↓reduceIte]
  · by_cases h32 : i ≤ 31
    · have hPi : prefixOf (S0 pre) H pub (finalStep F U B) i = Pf i := by
        rw [← prefixOf_step_congr (S0 pre) H pub B (finalStep F U B) i (fun j hj _ => by
          simp only [finalStep, show ¬ (34 ≤ j ∧ j < 40) by omega, ↓reduceIte])]
        exact prefix_free (S0 pre) [] H pub B i (by omega)
      rw [hPi]
      have hnot34 : ¬ (34 ≤ i ∧ i < 40) := by omega
      have hfs : finalStep F U B i (Pf i) = B i (Pf i) := by
        unfold finalStep; rw [ite_eq_right hnot34]
      rw [hfs]
      have hc : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [dite_eq_right h25, ite_eq_left rfl,
          show ∀ P, B 25 P = .payload (CircleRecordCodec.message (openRule P).row25) from fun _ => rfl,
          show ∀ Pf', (oOf Pf' openRule).row25 = (openRule (Pf' 25)).row25 from fun _ => rfl]
      · rw [dite_eq_right h25, ite_eq_right (by intro h; cases h), ite_eq_left rfl,
          show ∀ P, B 26 P = .payload (CircleRecordCodec.message (openRule P).row26) from fun _ => rfl,
          show ∀ Pf', (oOf Pf' openRule).row26 = (openRule (Pf' 26)).row26 from fun _ => rfl]
      · rw [dite_eq_right h25, ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_left rfl,
          show ∀ P, B 27 P = .payload (OpeningRecordCodec.message (openRule P).row27) from fun _ => rfl,
          show ∀ Pf', (oOf Pf' openRule).row27 = (openRule (Pf' 27)).row27 from fun _ => rfl]
      · rw [dite_eq_right h25, ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_left rfl,
          show ∀ P, B 28 P = .payload (OpeningRecordCodec.message (openRule P).row28) from fun _ => rfl,
          show ∀ Pf', (oOf Pf' openRule).row28 = (openRule (Pf' 28)).row28 from fun _ => rfl]
      · rw [dite_eq_right h25, ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_left rfl,
          show ∀ P, B 29 P = .payload (OpeningRecordCodec.message (openRule P).row29) from fun _ => rfl,
          show ∀ Pf', (oOf Pf' openRule).row29 = (openRule (Pf' 29)).row29 from fun _ => rfl]
      · rw [dite_eq_right h25, ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_left rfl,
          show ∀ P, B 30 P = .second (OpeningRecordCodec.message (openRule P).row30) (vRule P) from fun _ => rfl,
          show ∀ Pf', (oOf Pf' openRule).row30 = (openRule (Pf' 30)).row30 from fun _ => rfl]
      · rw [dite_eq_right h25, ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_left rfl,
          show ∀ P, B 31 P = .payload (OpeningRecordCodec.message (openRule P).row31) from fun _ => rfl,
          show ∀ Pf', (oOf Pf' openRule).row31 = (openRule (Pf' 31)).row31 from fun _ => rfl]
    · by_cases h33 : i ≤ 33
      · have hnot34 : ¬ (34 ≤ i ∧ i < 40) := by omega
        have hfs : finalStep F U B i (prefixOf (S0 pre) H pub (finalStep F U B) i) =
            B i (prefixOf (S0 pre) H pub (finalStep F U B) i) := by
          unfold finalStep; rw [ite_eq_right hnot34]
        rw [hfs]
        have hc : i = 32 ∨ i = 33 := by omega
        rcases hc with rfl | rfl
        · rw [dite_eq_right h25, ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h),
            ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h),
            ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h),
            ite_eq_right (by intro h; cases h), ite_eq_left rfl,
            show ∀ P, B 32 P = .payload rhoMsg from fun _ => rfl]
        · rw [dite_eq_right h25, ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h),
            ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h),
            ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h),
            ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h), ite_eq_left rfl,
            show ∀ P, B 33 P = .payload rhoMsg from fun _ => rfl]
      · have hne : ∀ k < 34, i ≠ k := fun k hk heq => by omega
        by_cases h40 : i < 40
        · have h34 : 34 ≤ i ∧ i < 40 := by omega
          have hfs : finalStep F U B i (prefixOf (S0 pre) H pub (finalStep F U B) i) =
              let pair := finalPair F U (prefixOf (S0 pre) H pub (finalStep F U B) i) (i - 34)
              AspisR33.claimsMessage pair.1 pair.2 := by
            unfold finalStep; rw [ite_eq_left h34]
          rw [hfs, dite_eq_right h25,
            ite_eq_right (hne 25 (by decide)), ite_eq_right (hne 26 (by decide)),
            ite_eq_right (hne 27 (by decide)), ite_eq_right (hne 28 (by decide)),
            ite_eq_right (hne 29 (by decide)), ite_eq_right (hne 30 (by decide)),
            ite_eq_right (hne 31 (by decide)), ite_eq_right (hne 32 (by decide)),
            ite_eq_right (hne 33 (by decide)), dite_eq_left h40]
          have hidx : 34 + (i - 34) = i := by omega
          have hpr : pairs ⟨i - 34, by omega⟩ =
              finalPair F U (prefixOf (S0 pre) H pub (finalStep F U B) i) (i - 34) := by
            change finalPair F U (prefixOf (S0 pre) H pub (finalStep F U B) (34 + (i - 34))) (i - 34) = _
            rw [hidx]
          rw [hpr]
        · have hnot34 : ¬ (34 ≤ i ∧ i < 40) := by omega
          have hfs : finalStep F U B i (prefixOf (S0 pre) H pub (finalStep F U B) i) =
              B i (prefixOf (S0 pre) H pub (finalStep F U B) i) := by
            unfold finalStep; rw [ite_eq_right hnot34]
          rw [hfs]
          unfold B baseRuleCausal
          rw [dite_eq_right h25, dite_eq_right h25,
            ite_eq_right (hne 25 (by decide)), ite_eq_right (hne 25 (by decide)),
            ite_eq_right (hne 26 (by decide)), ite_eq_right (hne 26 (by decide)),
            ite_eq_right (hne 27 (by decide)), ite_eq_right (hne 27 (by decide)),
            ite_eq_right (hne 28 (by decide)), ite_eq_right (hne 28 (by decide)),
            ite_eq_right (hne 29 (by decide)), ite_eq_right (hne 29 (by decide)),
            ite_eq_right (hne 30 (by decide)), ite_eq_right (hne 30 (by decide)),
            ite_eq_right (hne 31 (by decide)), ite_eq_right (hne 31 (by decide)),
            ite_eq_right (hne 32 (by decide)), ite_eq_right (hne 33 (by decide)),
            dite_eq_right h40]

theorem packed_wire_eq_storedOf
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (salts : Nat → Nat → State)
    (q : Fin 22 → Fin 262144)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (F : ℕ → EW) (U : KQ → ℕ → EW) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let c1D := HonestWordPacking.c1 c1w
    let c2D := HonestWordPacking.c2 (c2Rule (Pf 2))
    let vD := HonestFoldedPadded.foldedPadded (vRule (Pf 30))
    let pre := preC semRule r0 c1w c2Rule openRule vRule H pub
      (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2
    let pairs := pairsOf pre H pub F U B
    (PackedW10.result q r0 (semOf Pf semRule) (oOf Pf openRule)
      c1w (c2Rule (Pf 2)) (vRule (Pf 30)) salts n0 n1 n2 pairs).wire =
      storedOf pre H pub F U B := by
  intro B Pf c1D c2D vD pre pairs
  unfold PackedW10.result
  rw [← vQ_foldedPadded q (vRule (Pf 30))]
  rfl

theorem chalAt_32_free (stored : Bytes) (H : Bytes → State) (pub : AspisRR.Public) (B : Step) :
    chalVal (chalAt [] H pub B 32) = chalVal (chalAt stored H pub B 32) := by
  unfold chalAt msgAt rowMsg
  rw [prefix_free stored [] H pub B 32 (by omega)]
  simp only [show (32 : Nat) ≠ 33 by decide, ↓reduceIte]

theorem prefix_33_S0 (stored : Bytes) (H : Bytes → State) (pub : AspisRR.Public)
    (F : Nat → EW) (U : KQ → Nat → EW) (B : Step) :
    prefixOf [] H pub B 33 = prefixOf stored H pub (finalStep F U B) 33 := by
  have h1 := prefix_free stored [] H pub B 33 (by omega)
  have h2 := prefixOf_step_congr stored H pub B (finalStep F U B) 33 (fun i hi _ => by
    unfold finalStep; rw [ite_eq_right (by omega)])
  exact h1.symm.trans h2

theorem rep33_eq (stored : Bytes) (H : Bytes → State) (pub : AspisRR.Public)
    (F : Nat → EW) (U : KQ → Nat → EW) (B : Step)
    (P33 : LiteralTranscript.Prefix) (hP : P33 = prefixOf [] H pub B 33)
    (ab : EW × EW) (hab : (AspisR33.read33 stored P33).getD (0, 0) = ab) :
    (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P33))
      33 (AspisR33.claimsPayload ab.1 ab.2))).2.1 =
      chalAt stored H pub (finalStep F U B) 33 := by
  subst hP
  have hP33_S0 : prefixOf [] H pub B 33 = prefixOf stored H pub (finalStep F U B) 33 :=
    prefix_33_S0 stored H pub F U B
  have hder33 : AspisR33.derived33 stored (prefixOf [] H pub B 33) = AspisR33.claimsMessage ab.1 ab.2 := by
    rw [derived33_eq_claimsMessage stored (prefixOf [] H pub B 33), hab]
  have hmsg33 : rowMsg stored (finalStep F U B) 33 (prefixOf stored H pub (finalStep F U B) 33) =
      AspisR33.claimsMessage ab.1 ab.2 := by
    rw [← hP33_S0]; simp only [rowMsg, ↓reduceIte]; exact hder33
  have h := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B 33)
    33 (by omega) (by omega) (by omega) (by omega)
    (AspisR33.claimsMessage ab.1 ab.2)
    (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload ab.1 ab.2)
      (AspisR33.claimsPayload_length ab.1 ab.2))
    rfl (AspisR33.claimsPayload ab.1 ab.2) (claimsRow_frame_bytes ab.1 ab.2)
  rw [chalAt, msgAt, hmsg33, ← hP33_S0]; exact h

theorem prefix_34_S0 (stored : Bytes) (H : Bytes → State) (pub : AspisRR.Public)
    (F : Nat → EW) (U : KQ → Nat → EW) (B : Step) :
    (prefixOf [] H pub B 33).ext (AspisR33.derived33 stored (prefixOf [] H pub B 33))
      (chalAt stored H pub (finalStep F U B) 33) =
      prefixOf stored H pub (finalStep F U B) 34 := by
  rw [prefix_33_S0 stored H pub F U B]
  exact prefix_succ_33 stored H pub (finalStep F U B)

theorem pf_all33_eq (pre : Bytes) (H H_all : Bytes → State) (pub : AspisRR.Public)
    (F : Nat → EW) (U : KQ → Nat → EW) (B : Step) (msgAt_rec : Nat → LiteralTranscript.Message)
    (hmsg : msgAt_rec = proofOf (storedOf pre H pub F U B) H pub (finalStep F U B))
    (hPf_stored : ∀ n, prefixOf (storedOf pre H pub F U B) H pub (finalStep F U B) n =
      prefixOf (S0 pre) H pub (finalStep F U B) n)
    (hSamp : ∀ i < 33,
      (eval H (LiteralByteSampler.samp i (prefixOf [] H pub B i) (rowMsg [] B i (prefixOf [] H pub B i))).toProgram).2 =
      (eval H_all (LiteralByteSampler.samp i (prefixOf [] H pub B i) (rowMsg [] B i (prefixOf [] H pub B i))).toProgram).2) :
    prefixOf [] H_all pub (fun i _ => msgAt_rec i) 33 = prefixOf [] H pub B 33 := by
  symm
  apply prefixOf_H_congr [] H H_all pub B (fun i _ => msgAt_rec i) 33
  · intro i hi _
    rw [hmsg]; unfold proofOf; rw [hPf_stored i]
    have hPi : prefixOf (S0 pre) H pub (finalStep F U B) i = prefixOf [] H pub B i := by
      rw [← prefixOf_step_congr (S0 pre) H pub B (finalStep F U B) i (fun j hj _ => by
        unfold finalStep; rw [ite_eq_right (by omega)])]
      exact prefix_free (S0 pre) [] H pub B i (by omega)
    rw [hPi]; unfold finalStep; rw [ite_eq_right (by omega)]
  · exact hSamp

theorem pf_all40_eq (pre p_wire : Bytes) {sem}
    (H H_all : Bytes → State) (pub : AspisRR.Public)
    (F : Nat → EW) (U : KQ → Nat → EW) (B : Step) (msgAt_rec : Nat → LiteralTranscript.Message)
    (hpreLen : pre.length = 55431) (hparsePre : HonestParse pre sem)
    (hp_wire : p_wire = storedOf pre H pub F U B)
    (hmsg : msgAt_rec = proofOf (storedOf pre H pub F U B) H pub (finalStep F U B))
    (hPf_stored : ∀ n, prefixOf (storedOf pre H pub F U B) H pub (finalStep F U B) n =
      prefixOf (S0 pre) H pub (finalStep F U B) n)
    (hSamp33 : ∀ i < 33,
      (eval H (LiteralByteSampler.samp i (prefixOf [] H pub B i) (rowMsg [] B i (prefixOf [] H pub B i))).toProgram).2 =
      (eval H_all (LiteralByteSampler.samp i (prefixOf [] H pub B i) (rowMsg [] B i (prefixOf [] H pub B i))).toProgram).2)
    (P33 : LiteralTranscript.Prefix) (hP : P33 = prefixOf [] H pub B 33)
    (ab : EW × EW) (hab : (AspisR33.read33 (S0 pre) P33).getD (0, 0) = ab)
    (r33_evs fin_evs : List SEvent)
    (hr33 : r33_evs = (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P33))
      33 (AspisR33.claimsPayload ab.1 ab.2))).2.2)
    (hfin : fin_evs = (eval H (finalRowsProg pub F U 34 6
      (prefixOf (S0 pre) H pub (finalStep F U B) 34))).2.2)
    (hHall_r33 : ∀ kv ∈ (r33_evs.flatMap SEvent.erase).flatMap
      (eventReadsNode AspisRR.RoundKS23.node pub), H_all kv.1 = H kv.1)
    (hHall_fin : ∀ kv ∈ (fin_evs.flatMap SEvent.erase).flatMap
      (eventReadsNode AspisRR.RoundKS23.node pub), H_all kv.1 = H kv.1) :
    prefixOf p_wire H_all pub (fun i _ => msgAt_rec i) 40 =
      prefixOf p_wire H pub (finalStep F U B) 40 := by
  subst hP; subst hr33; subst hfin
  symm
  apply prefixOf_H_congr p_wire H H_all pub (finalStep F U B) (fun i _ => msgAt_rec i) 40
  · intro i hi _
    rw [hmsg, hp_wire]; rfl
  · intro i hi
    rw [hp_wire, hPf_stored i]
    by_cases h33 : i < 33
    · have hPi : prefixOf (S0 pre) H pub (finalStep F U B) i = prefixOf [] H pub B i := by
        rw [← prefixOf_step_congr (S0 pre) H pub B (finalStep F U B) i (fun j hj _ => by
          unfold finalStep; rw [ite_eq_right (by omega)])]
        exact prefix_free (S0 pre) [] H pub B i (by omega)
      rw [hPi]
      have hstep : finalStep F U B i (prefixOf [] H pub B i) = B i (prefixOf [] H pub B i) := by
        unfold finalStep; rw [ite_eq_right (by omega)]
      simp only [rowMsg, show i ≠ 33 by omega, ↓reduceIte, hstep]
      have hrm : B i (prefixOf [] H pub B i) = rowMsg [] B i (prefixOf [] H pub B i) := by
        simp only [rowMsg, show i ≠ 33 by omega, ↓reduceIte]
      rw [hrm]
      exact hSamp33 i h33
    · by_cases heq33 : i = 33
      · subst heq33
        have hP33_S0 : prefixOf [] H pub B 33 = prefixOf (S0 pre) H pub (finalStep F U B) 33 :=
          prefix_33_S0 (S0 pre) H pub F U B
        have hder33 : AspisR33.derived33 (S0 pre) (prefixOf [] H pub B 33) = AspisR33.claimsMessage ab.1 ab.2 := by
          rw [derived33_eq_claimsMessage (S0 pre) (prefixOf [] H pub B 33), hab]
        have hrep33 := rep33_eq (S0 pre) H pub F U B (prefixOf [] H pub B 33) rfl ab hab
        have hmsg33 : rowMsg (S0 pre) (finalStep F U B) 33 (prefixOf (S0 pre) H pub (finalStep F U B) 33) =
            AspisR33.claimsMessage ab.1 ab.2 := by
          rw [← hP33_S0]; simp only [rowMsg, ↓reduceIte]; exact hder33
        have hHev33 := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H_all (prefixOf [] H pub B 33)
          33 (by omega) (by omega) (by omega) (by omega)
          (AspisR33.claimsMessage ab.1 ab.2)
          (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload ab.1 ab.2)
            (AspisR33.claimsPayload_length ab.1 ab.2))
          rfl (AspisR33.claimsPayload ab.1 ab.2) (claimsRow_frame_bytes ab.1 ab.2)
        have hpeq : eval H_all (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (prefixOf [] H pub B 33)))
            33 (AspisR33.claimsPayload ab.1 ab.2)) =
            eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (prefixOf [] H pub B 33)))
            33 (AspisR33.claimsPayload ab.1 ab.2)) := by
          apply eval_congr_log H H_all; intro kv hkv; apply hHall_r33 kv
          simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil,
            List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase,
            eventReadsNode] at hkv ⊢
          exact hkv
        have hderEq : rowMsg (storedOf pre H pub F U B) (finalStep F U B) 33
            (prefixOf (S0 pre) H pub (finalStep F U B) 33) = AspisR33.claimsMessage ab.1 ab.2 := by
          simp only [rowMsg, ↓reduceIte]
          unfold storedOf
          rw [derived33_cert pre sem hpreLen hparsePre (pairsOf pre H pub F U B) c0]
          rw [← hP33_S0]; exact hder33
        rw [hderEq, ← hP33_S0, ← hHev33, hpeq, hrep33, chalAt, msgAt, hmsg33, ← hP33_S0]
      · have h34 : 34 ≤ i := by omega
        have hrm : rowMsg (storedOf pre H pub F U B) (finalStep F U B) i (prefixOf (S0 pre) H pub (finalStep F U B) i) =
            rowMsg (S0 pre) (finalStep F U B) i (prefixOf (S0 pre) H pub (finalStep F U B) i) := by
          simp only [rowMsg, show i ≠ 33 by omega, ↓reduceIte]
        rw [hrm]
        exact finalRowsProg_H_congr pub H H_all (S0 pre) F U B 34 6 (by omega) (by omega) hHall_fin i h34 hi

theorem plainOpenRowProg_findRow_ne (pub : AspisRR.Public) (H : Bytes → State)
    (st : State) (r row : Nat) (payload : Bytes) (hne : r ≠ row) :
    findRowBytes row ((eval H (plainOpenRowProg AspisRR.RoundKS23.node pub st r payload)).2.2.flatMap SEvent.erase) = none := by
  simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    SEvent.erase, findRowBytes, hne, ↓reduceIte]

theorem packed_congr
    {q r0 sem o c1w c2w vw salts pairs}
    {n0a n0b : Fin (32 * 296) → Fin 256}
    {n1a n1b : Fin (32 * 296) → Fin 256}
    {n2a n2b : Fin (32 * 254) → Fin 256}
    (h0 : n0a = n0b) (h1 : n1a = n1b) (h2 : n2a = n2b) :
    PackedW10.result q r0 sem o c1w c2w vw salts n0a n1a n2a pairs =
    PackedW10.result q r0 sem o c1w c2w vw salts n0b n1b n2b pairs := by
  subst h0; subst h1; subst h2; rfl

theorem reconstruct_some_congr {slicer pub coins evs}
    {msgAt_a msgAt_b : Nat → LiteralTranscript.Message}
    {pa pb} {tra trb} {q : Fin 22 → Fin 262144}
    (h : reconstructInputW17 slicer pub coins evs = some (Input.mk pub msgAt_a pa.wire, tra, pa, q))
    (hpa : pa = pb) (htra : tra = trb) (hmsg : msgAt_a = msgAt_b) :
    reconstructInputW17 slicer pub coins evs = some (Input.mk pub msgAt_b pb.wire, trb, pb, q) := by
  subst hpa; subst htra; subst hmsg; exact h


end AspisRefine.HonestConcreteCompleteW17
end
