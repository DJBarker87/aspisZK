import AspisHonestConcretePhase3PrepW17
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

private theorem plainOpenRowProg_reads_sound_pre33 (pub : AspisRR.Public) (H : Bytes → State)
    (st : State) (r : Nat) (payload : Bytes) :
    ∀ kv ∈ (((eval H (plainOpenRowProg AspisRR.RoundKS23.node pub st r payload)).2.2).flatMap SEvent.erase).flatMap
      (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1 := by
  intro kv hkv
  simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    SEvent.erase, eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl | rfl <;> rfl

/-- Pre-row-33 congruence lemma: on `H_ev := oracleOfEvents ... evsPre33`, the reconstructed
`pre`, `sem`, `o`, `rhoV`, and `data` agree with the canonical oracle `H`. -/
theorem wAttempt_phase3_pre33
    (slicer : CoinSlicer)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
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
    let c2w := c2Rule (Pf 2)
    let vw := vRule (Pf 30)
    let r1 := root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 c2w) rand.salts
    let r2 := root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded vw) rand.salts
    let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C rand.gCol dCol reg sorted padQ checks r1
    let openR := openRuleOfRoot2 C rand.gCol dCol reg sorted padQ r2
    let B_ev := baseRuleCausal semR r0 c1w c2Rule openR vRule
    (q : Fin 22 → Fin 262144) →
    let c1D := HonestWordPacking.c1 c1w
    let c2D := HonestWordPacking.c2 c2w
    let vD := HonestFoldedPadded.foldedPadded vw
    let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
    let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
    let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q
    let pre := preC semRule r0 c1w c2Rule openRule vRule H pub
      (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2
    let sem := semC semRule r0 c1w c2Rule openRule vRule H pub
    let o := oC semRule r0 c1w c2Rule openRule vRule H pub
    let rhoV := chalVal (chalAt (S0 pre) H pub B 32)
    let data := dataOf (S0 pre) H pub B o semRule ⟨S0 pre, sem⟩ q
    ∀ (evPre : SEvent) (evsP1 evsP2a evsP2b evs32 : List SEvent),
      evPre = (eval H (prefixProg pub k rand.maskNonce)).2.2.2 →
      evsP1 = (eval H (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts)).2.2.2.2.2 →
      evsP2a = (eval H (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2))).2.2.2.2 →
      evsP2b = (eval H (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts (Pf 30))).2.2.2.2.2 →
      evs32 = (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 32)))
        32 (OpeningRecordCodec.encodePayload .rho ()))).2.2 →
      let evsPre33 := (((evPre :: evsP1) ++ evsP2a) ++ evsP2b) ++ evs32
      let H_ev := oracleOfEvents AspisRR.RoundKS23.node pub (evsPre33.flatMap SEvent.erase)
      preC semR r0 c1w c2Rule openR vRule H_ev pub
        (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts)
        (merkleN0 AspisRR.RoundKS23.node H_ev c1D c2D vD rand.salts q)
        (merkleN1 AspisRR.RoundKS23.node H_ev c1D c2D vD rand.salts q)
        (merkleN2 AspisRR.RoundKS23.node H_ev c1D c2D vD rand.salts q) = pre ∧
      semC semR r0 c1w c2Rule openR vRule H_ev pub = sem ∧
      oC semR r0 c1w c2Rule openR vRule H_ev pub = o ∧
      chalVal (chalAt [] H pub B 32) = rhoV ∧
      dataOf (S0 pre) H_ev pub B_ev o semR ⟨S0 pre, sem⟩ q = data := by
  intro rand sw T reg sched sorted checks C dCol padQ c1w r0 c2Rule vRule semRule openRule B Pf
    c2w vw r1 r2 semR openR B_ev q c1D c2D vD n0 n1 n2 pre sem o rhoV data
    evPre evsP1 evsP2a evsP2b evs32 hevPre hevsP1 hevsP2a hevsP2b hevs32 evsPre33 H_ev
  obtain ⟨_, _, _, _, hpre_reads⟩ := prefixProg_erase pub H k rand.maskNonce
  have hp1 := phase1_spec pub H k sw checks C rand.gCol dCol reg sorted padQ rand.salts
    (fun P => root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts) openRule vRule
  rcases hp1 with ⟨_, _, _, _, _, _, _, _, _, hp1_reads, hp1_t0sub, hp1_Hev⟩
  have hp2a := phase2a_spec pub H k sw checks C rand.gCol dCol reg sorted padQ rand.salts
    (fun P => root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) vRule
  rcases hp2a with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp2a_reads, hp2a_t1sub, hp2a_Hev⟩
  have hp2b := phase2b_spec pub H k C rand.gCol dCol reg sorted padQ rand.salts semRule r0 c1w c2Rule
  rcases hp2b with ⟨_, _, _, _, _, _, _, _, _, hp2b_reads, hp2b_t2sub, hp2b_Hev⟩
  have hp2a_eqB : ∀ n, prefixOf [] H pub
      (baseRuleCausal
        (fun P => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc C rand.gCol dCol reg sorted padQ checks
          (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2RuleOfR rand.gCol reg sorted padQ P)) rand.salts) P)
        (root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol))) rand.salts)
        (rustC1Word (mBaseOf C) (m28Of dCol)) (c2RuleOfR rand.gCol reg sorted padQ)
        (fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
          (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P)
        vRule) n = Pf n := fun n => congrArg (fun s => prefixOf [] H pub s n) rfl
  have hp2b_eqB : ∀ n, prefixOf [] H pub
      (baseRuleCausal semRule r0 c1w c2Rule
        (fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
          (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRuleOfR C rand.gCol dCol reg sorted padQ P)) rand.salts) P)
        (vRuleOfR C rand.gCol dCol reg sorted padQ)) n = Pf n := fun n => congrArg (fun s => prefixOf [] H pub s n) rfl
  have hr0_eq : root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol))) rand.salts = r0 := rfl
  rw [← hevPre] at hpre_reads
  rw [← hevsP1] at hp1_reads hp1_t0sub hp1_Hev
  rw [hp2a_eqB, hr0_eq] at hp2a_reads hp2a_t1sub hp2a_Hev
  rw [← hevsP2a] at hp2a_reads hp2a_t1sub hp2a_Hev
  rw [hp2b_eqB] at hp2b_reads hp2b_t2sub hp2b_Hev
  rw [← hevsP2b] at hp2b_reads hp2b_t2sub hp2b_Hev
  let evs2b := ((evPre :: evsP1) ++ evsP2a) ++ evsP2b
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
  have hreads_r32 : ∀ kv ∈ (evs32.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv.2 = H kv.1 := by
    rw [hevs32]; exact plainOpenRowProg_reads_sound_pre33 pub H _ 32 _
  have hreads_pre33 : ∀ kv ∈ (evsPre33.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv.2 = H kv.1 :=
    reads_sound_append (reads_sound_append (reads_sound_append (reads_sound_cons hpre_reads hp1_reads) hp2a_reads) hp2b_reads) hreads_r32
  have hHev_pre33 : ∀ kv ∈ (evsPre33.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      H_ev kv.1 = H kv.1 :=
    fun kv hkv => oracleOfEvents_eq_of_sound pub H (evsPre33.flatMap SEvent.erase) hreads_pre33 kv.1 ⟨kv.2, hkv⟩
  have hmem_p1 : ∀ kv ∈ (evsP1.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv ∈ (evsPre33.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub) := by
    intro kv hkv
    have h1 : kv ∈ ((evPre :: evsP1).flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub) := by
      rw [List.flatMap_cons, List.flatMap_append, List.mem_append]; exact Or.inr hkv
    have h2 : kv ∈ (evs2b.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub) := by
      change kv ∈ ((((evPre :: evsP1) ++ evsP2a) ++ evsP2b).flatMap SEvent.erase).flatMap _
      rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append, List.mem_append, List.mem_append]
      exact Or.inl (Or.inl h1)
    change kv ∈ ((evs2b ++ evs32).flatMap SEvent.erase).flatMap _
    rw [List.flatMap_append, List.flatMap_append, List.mem_append]; exact Or.inl h2
  have hmem_p2a : ∀ kv ∈ (evsP2a.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv ∈ (evsPre33.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub) := by
    intro kv hkv
    have h2 : kv ∈ (evs2b.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub) := by
      change kv ∈ ((((evPre :: evsP1) ++ evsP2a) ++ evsP2b).flatMap SEvent.erase).flatMap _
      rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append, List.mem_append, List.mem_append]
      exact Or.inl (Or.inr hkv)
    change kv ∈ ((evs2b ++ evs32).flatMap SEvent.erase).flatMap _
    rw [List.flatMap_append, List.flatMap_append, List.mem_append]; exact Or.inl h2
  have hmem_p2b : ∀ kv ∈ (evsP2b.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv ∈ (evsPre33.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub) := by
    intro kv hkv
    have h2 : kv ∈ (evs2b.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub) := by
      change kv ∈ ((((evPre :: evsP1) ++ evsP2a) ++ evsP2b).flatMap SEvent.erase).flatMap _
      rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append, List.mem_append]
      exact Or.inr hkv
    change kv ∈ ((evs2b ++ evs32).flatMap SEvent.erase).flatMap _
    rw [List.flatMap_append, List.flatMap_append, List.mem_append]; exact Or.inl h2
  have hn0_eq : merkleN0 AspisRR.RoundKS23.node H_ev c1D c2D vD rand.salts q =
      merkleN0 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q := by
    apply merkleN0_congr H_ev H c1D c2D vD rand.salts q
    intro l hl j hj
    exact layerN_eq_of_commitTree_reads AspisRR.RoundKS23.node pub H H_ev ⟨k, 0⟩ .C1 0x71
      _ (rand.salts 0) (fun kv hkv => hHev_pre33 kv (hmem_p1 kv (hp1_t0sub kv hkv))) l hl j hj
  have hn1_eq : merkleN1 AspisRR.RoundKS23.node H_ev c1D c2D vD rand.salts q =
      merkleN1 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q := by
    apply merkleN1_congr H_ev H c1D c2D vD rand.salts q
    intro l hl j hj
    exact layerN_eq_of_commitTree_reads AspisRR.RoundKS23.node pub H H_ev ⟨k, 1⟩ .C2 0xf1
      _ (rand.salts 1) (fun kv hkv => hHev_pre33 kv (hmem_p2a kv (hp2a_t1sub kv hkv))) l hl j hj
  have hn2_eq : merkleN2 AspisRR.RoundKS23.node H_ev c1D c2D vD rand.salts q =
      merkleN2 AspisRR.RoundKS23.node H c1D c2D vD rand.salts q := by
    apply merkleN2_congr H_ev H c1D c2D vD rand.salts q
    intro l hl j hj
    exact layerN_eq_of_commitTree_reads AspisRR.RoundKS23.node pub H H_ev ⟨k, 2⟩ .folded 0x72
      _ (rand.salts 2) (fun kv hkv => hHev_pre33 kv (hmem_p2b kv (hp2b_t2sub kv hkv))) l hl j hj
  have hsemR_all : ∀ i : Fin 25, semR (Pf i.val) i = semRule (Pf i.val) i := by
    rintro ⟨iv, ilt⟩
    by_cases h0 : iv = 0
    · subst h0
      exact (semRuleOfRoot1_row0 sw.pubR sw.sp sw.hsem sw.pc
        C rand.gCol dCol reg sorted padQ checks r1 (Pf 0)).trans
        (semRuleOfRoot1_row0 sw.pubR sw.sp sw.hsem sw.pc
          C rand.gCol dCol reg sorted padQ checks _ (Pf 0)).symm
    · by_cases h1 : iv = 1
      · subst h1
        exact semRuleOfRoot1_eq_at1 sw.pubR sw.sp sw.hsem sw.pc
          C rand.gCol dCol reg sorted padQ checks r1 _ (Pf 1)
      · have hc2 : c2Rule (Pf iv) = c2w :=
          c2Rule_prefix_eq H pub B rand.gCol reg sorted padQ iv (by omega)
        exact congrArg (fun w => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
          C rand.gCol dCol reg sorted padQ checks
          (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 w) rand.salts) (Pf iv) ⟨iv, ilt⟩) hc2.symm
  have hopenR_all :
      (openR (Pf 25)).row25 = (openRule (Pf 25)).row25 ∧
      (openR (Pf 26)).row26 = (openRule (Pf 26)).row26 ∧
      (openR (Pf 27)).row27 = (openRule (Pf 27)).row27 ∧
      (openR (Pf 28)).row28 = (openRule (Pf 28)).row28 ∧
      (openR (Pf 29)).row29 = (openRule (Pf 29)).row29 ∧
      (openR (Pf 30)).row30 = (openRule (Pf 30)).row30 ∧
      (openR (Pf 31)).row31 = (openRule (Pf 31)).row31 := by
    refine ⟨(openRuleOfRoot2_eq_low C rand.gCol dCol reg sorted padQ r2 _ (Pf 25)).1,
      (openRuleOfRoot2_eq_low C rand.gCol dCol reg sorted padQ r2 _ (Pf 26)).2.1,
      (openRuleOfRoot2_eq_low C rand.gCol dCol reg sorted padQ r2 _ (Pf 27)).2.2.1,
      (openRuleOfRoot2_eq_low C rand.gCol dCol reg sorted padQ r2 _ (Pf 28)).2.2.2.1,
      (openRuleOfRoot2_eq_low C rand.gCol dCol reg sorted padQ r2 _ (Pf 29)).2.2.2.2,
      rfl, ?_⟩
    have hv31 : vRule (Pf 31) = vw :=
      vRule_prefix_eq H pub B C rand.gCol dCol reg sorted padQ 31 (by omega)
    show (openRuleOfRoot2 _ _ _ _ _ _ r2 (Pf 31)).row31 =
      (openRuleOfRoot2 _ _ _ _ _ _ (root2OfN _ _ (HonestFoldedPadded.foldedPadded (vRule (Pf 31))) rand.salts) (Pf 31)).row31
    rw [hv31]
  have hB_eq : ∀ i < 33, B i (Pf i) = B_ev i (Pf i) := by
    intro i hi
    by_cases h25 : i < 25
    · simp only [B, B_ev, baseRuleCausal, dite_eq_left h25, HonestSemanticReader.rowMessage,
        HonestSemanticReader.message]
      have hs := hsemR_all ⟨i, h25⟩
      rw [hs]
    · have hcases : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ∀ P, B 25 P = .payload (CircleRecordCodec.message (openRule P).row25) from fun _ => rfl,
          show ∀ P, B_ev 25 P = .payload (CircleRecordCodec.message (openR P).row25) from fun _ => rfl, hopenR_all.1]
      · rw [show ∀ P, B 26 P = .payload (CircleRecordCodec.message (openRule P).row26) from fun _ => rfl,
          show ∀ P, B_ev 26 P = .payload (CircleRecordCodec.message (openR P).row26) from fun _ => rfl, hopenR_all.2.1]
      · rw [show ∀ P, B 27 P = .payload (OpeningRecordCodec.message (openRule P).row27) from fun _ => rfl,
          show ∀ P, B_ev 27 P = .payload (OpeningRecordCodec.message (openR P).row27) from fun _ => rfl, hopenR_all.2.2.1]
      · rw [show ∀ P, B 28 P = .payload (OpeningRecordCodec.message (openRule P).row28) from fun _ => rfl,
          show ∀ P, B_ev 28 P = .payload (OpeningRecordCodec.message (openR P).row28) from fun _ => rfl, hopenR_all.2.2.2.1]
      · rw [show ∀ P, B 29 P = .payload (OpeningRecordCodec.message (openRule P).row29) from fun _ => rfl,
          show ∀ P, B_ev 29 P = .payload (OpeningRecordCodec.message (openR P).row29) from fun _ => rfl, hopenR_all.2.2.2.2.1]
      · rw [show ∀ P, B 30 P = .second (OpeningRecordCodec.message (openRule P).row30) (vRule P) from fun _ => rfl,
          show ∀ P, B_ev 30 P = .second (OpeningRecordCodec.message (openR P).row30) (vRule P) from fun _ => rfl, hopenR_all.2.2.2.2.2.1]
      · rw [show ∀ P, B 31 P = .payload (OpeningRecordCodec.message (openRule P).row31) from fun _ => rfl,
          show ∀ P, B_ev 31 P = .payload (OpeningRecordCodec.message (openR P).row31) from fun _ => rfl, hopenR_all.2.2.2.2.2.2]
      · rw [show ∀ P, B 32 P = .payload rhoMsg from fun _ => rfl,
          show ∀ P, B_ev 32 P = .payload rhoMsg from fun _ => rfl]
  have hSamp_pre33 : ∀ i < 33,
      (eval H (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2 =
      (eval H_ev (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2 := by
    intro i hi
    by_cases h2 : i < 2
    · exact hp1_Hev H_ev (fun kv hkv => hHev_pre33 kv (hmem_p1 kv hkv)) i h2
    · by_cases h30 : i < 30
      · exact hp2a_Hev H_ev (fun kv hkv => hHev_pre33 kv (hmem_p2a kv hkv)) i (by omega) h30
      · by_cases h32 : i < 32
        · exact hp2b_Hev H_ev (fun kv hkv => hHev_pre33 kv (hmem_p2b kv hkv)) i (by omega) h32
        · have hi32 : i = 32 := by omega
          subst hi32
          have hHev32 := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H_ev (Pf 32)
            32 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 32 (Pf 32))
            (OpeningRecordCodec.message (row := .rho) ())
            (by rw [hrow32]; rfl) _ (openRow_frame_bytes .rho _)
          have hpeq : eval H_ev (plainOpenRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 32)))
              32 (OpeningRecordCodec.encodePayload .rho ())) =
              eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 32)))
              32 (OpeningRecordCodec.encodePayload .rho ())) := by
            apply eval_congr_log H H_ev; intro kv hkv; apply hHev_pre33 kv
            change kv ∈ ((evs2b ++ evs32).flatMap SEvent.erase).flatMap _
            rw [List.flatMap_append, List.flatMap_append, List.mem_append]; right
            rw [hevs32]
            simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil,
              List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase,
              eventReadsNode] at hkv ⊢
            exact hkv
          rw [← hHev32, hpeq, hrep32, chalAt, msgAt]
  have hPf_ev : ∀ n ≤ 33, prefixOf [] H pub B n = prefixOf [] H_ev pub B_ev n := fun n hn =>
    prefixOf_H_congr [] H H_ev pub B B_ev n
      (fun i hi _ => hB_eq i (by omega))
      (fun i hi => hSamp_pre33 i (by omega))
  have hsp_eq : spC semR r0 c1w c2Rule openR vRule H_ev pub = spC semRule r0 c1w c2Rule openRule vRule H pub := by
    funext i; unfold spC semOf PfC; rw [← hPf_ev i.val (by have := i.isLt; omega)]; exact hsemR_all i
  have ho_eq : oC semR r0 c1w c2Rule openR vRule H_ev pub = o := by
    unfold o oC oOf PfC
    rw [← hPf_ev 25 (by omega), ← hPf_ev 26 (by omega), ← hPf_ev 27 (by omega),
      ← hPf_ev 28 (by omega), ← hPf_ev 29 (by omega), ← hPf_ev 30 (by omega), ← hPf_ev 31 (by omega)]
    rcases hopenR_all with ⟨h25, h26, h27, h28, h29, h30, h31⟩
    rw [h25, h26, h27, h28, h29, h30, h31]
  refine ⟨?_, ?_, ho_eq, chalAt_32_free (S0 pre) H pub B, ?_⟩
  · unfold pre preC; rw [hsp_eq, ho_eq, hn0_eq, hn1_eq, hn2_eq]
  · unfold sem semC; rw [hsp_eq, ho_eq]
  · symm
    apply dataOf_congr (S0 pre) H H_ev pub B B_ev o semRule semR ⟨S0 pre, sem⟩ q
    · intro n hn
      rw [prefix_free (S0 pre) [] H pub B n hn, prefix_free (S0 pre) [] H_ev pub B_ev n hn]
      exact hPf_ev n hn
    · intro i
      rw [prefix_free (S0 pre) [] H pub B i.val (by have := i.isLt; omega)]
      exact (hsemR_all i).symm

end AspisRefine.HonestConcreteCompleteW17
end
