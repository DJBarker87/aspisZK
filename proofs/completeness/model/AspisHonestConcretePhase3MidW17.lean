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

private theorem plainOpenRowProg_reads_sound (pub : AspisRR.Public) (H : Bytes → State)
    (st : State) (r : Nat) (payload : Bytes) :
    ∀ kv ∈ (((eval H (plainOpenRowProg AspisRR.RoundKS23.node pub st r payload)).2.2).flatMap SEvent.erase).flatMap
      (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1 := by
  intro kv hkv
  simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    SEvent.erase, eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl | rfl <;> rfl

/-- Phase 3 reconstruction lemma: on the full attempt event log `evsAll`, `reconstructInputW17`
reconstructs `(⟨pub, pf, p.wire⟩, tr, p, q)`. -/
theorem wAttempt_phase3_hrec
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
    (q : Fin 22 → Fin 262144) →
    (hq33 : OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q) →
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
    let ab33 := (AspisR33.read33 (S0 pre) (Pf 33)).getD (0, 0)
    ∀ (evPre : SEvent) (evsP1 evsP2a evsP2b evs32 : List SEvent),
      evPre = (eval H (prefixProg pub k rand.maskNonce)).2.2.2 →
      evsP1 = (eval H (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts)).2.2.2.2.2 →
      evsP2a = (eval H (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2))).2.2.2.2 →
      evsP2b = (eval H (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts (Pf 30))).2.2.2.2.2 →
      evs32 = (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 32)))
        32 (OpeningRecordCodec.encodePayload .rho ()))).2.2 →
      ∃ (evs33 : List SEvent) (P40 : LiteralTranscript.Prefix) (evsFin : List SEvent),
        (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 33)))
          33 (AspisR33.claimsPayload ab33.1 ab33.2))).2 =
          (chalAt (S0 pre) H pub (finalStep F U B) 33, evs33) ∧
        (eval H (finalRowsProg pub F U 34 6 (prefixOf (S0 pre) H pub (finalStep F U B) 34))).2 =
          (P40, evsFin) ∧
        let evsAll := ((((evPre :: evsP1) ++ evsP2a) ++ evsP2b) ++ evs32) ++ evs33 ++ evsFin
        reconstructInputW17 slicer pub coins (evsAll.flatMap SEvent.erase) =
          some (⟨pub, pf, p.wire⟩, tr, p, q) := by
  intro rand sw T reg sched sorted checks C dCol padQ c1w r0 c2Rule vRule semRule openRule B Pf
    q hq33 c1D c2D vD n0 n1 n2 pre sem o rhoV data F U pairs p pf tr ab33
    evPre evsP1 evsP2a evsP2b evs32
    hevPre hevsP1 hevsP2a hevsP2b hevs32
  set res33 := (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
    (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 33)))
    33 (AspisR33.claimsPayload ab33.1 ab33.2))).2 with hres33_eq
  set finRes := (eval H (finalRowsProg pub F U 34 6 (prefixOf (S0 pre) H pub (finalStep F U B) 34))).2 with hfinRes_eq
  have hrep33 : res33.1 = chalAt (S0 pre) H pub (finalStep F U B) 33 := by
    rw [hres33_eq]; exact rep33_eq (S0 pre) H pub F U B (Pf 33) rfl ab33 rfl
  refine ⟨res33.2, finRes.1, finRes.2, hres33_eq.symm.trans (prod_eq_of_fst res33 _ hrep33),
    hfinRes_eq.symm.trans (Prod.mk.eta (p := finRes)).symm, ?_⟩
  set evs33 := res33.2 with hevs33_s
  set evsFin := finRes.2 with hevsFin_s
  have hevs33 : evs33 = (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 33)))
      33 (AspisR33.claimsPayload ab33.1 ab33.2))).2.2 :=
    hevs33_s.trans (congrArg Prod.snd hres33_eq)
  have hevsFin : evsFin = (eval H (finalRowsProg pub F U 34 6 (prefixOf (S0 pre) H pub (finalStep F U B) 34))).2.2 :=
    hevsFin_s.trans (congrArg Prod.snd hfinRes_eq)
  let evsAll := ((((evPre :: evsP1) ++ evsP2a) ++ evsP2b) ++ evs32) ++ evs33 ++ evsFin
  change reconstructInputW17 slicer pub coins (evsAll.flatMap SEvent.erase) =
    some (⟨pub, pf, p.wire⟩, tr, p, q)
  obtain ⟨hpre_k, hpre_noStart, hpre_noLeaf, hpre_noRow, hpre_reads⟩ := prefixProg_erase pub H k rand.maskNonce
  have hp1 := phase1_spec pub H k sw checks C rand.gCol dCol reg sorted padQ rand.salts
    (fun P => root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts) openRule vRule
  rcases hp1 with ⟨_, _, _, _, hp1_start, hp1_leaf0, hp1_leaf0_other,
    hp1_row1, hp1_rowge2, hp1_reads, hp1_t0sub, hp1_Hev⟩
  have hp2a := phase2a_spec pub H k sw checks C rand.gCol dCol reg sorted padQ rand.salts
    (fun P => root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) vRule
  rcases hp2a with ⟨_, _, _, hp2a_leaf1, hp2a_leaf1_other,
    hp2a_sem, hp2a_r25, hp2a_r26, hp2a_r27, hp2a_r28, hp2a_r29, hp2a_rowge30,
    hp2a_reads, hp2a_t1sub, hp2a_Hev⟩
  have hp2b := phase2b_spec pub H k C rand.gCol dCol reg sorted padQ rand.salts semRule r0 c1w c2Rule
  rcases hp2b with ⟨_, _, _, _, hp2b_leaf2, hp2b_leaf2_other,
    hp2b_r30, hp2b_r31, hp2b_rowge32, hp2b_reads, hp2b_t2sub, hp2b_Hev⟩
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
  have hp2a_eqB_fn : prefixOf [] H pub
      (baseRuleCausal
        (fun P => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc C rand.gCol dCol reg sorted padQ checks
          (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2RuleOfR rand.gCol reg sorted padQ P)) rand.salts) P)
        (root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol))) rand.salts)
        (rustC1Word (mBaseOf C) (m28Of dCol)) (c2RuleOfR rand.gCol reg sorted padQ)
        (fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
          (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P)
        vRule) = Pf := funext hp2a_eqB
  have hc2_eq : c2RuleOfR rand.gCol reg sorted padQ = c2Rule := rfl
  have hv_eq : vRuleOfR C rand.gCol dCol reg sorted padQ = vRule := rfl
  rw [← hevPre] at hpre_k hpre_noStart hpre_noLeaf hpre_noRow hpre_reads
  rw [← hevsP1] at hp1_start hp1_leaf0 hp1_leaf0_other hp1_row1 hp1_rowge2 hp1_reads hp1_t0sub hp1_Hev
  rw [hr0_eq] at hp1_start
  rw [hp2a_eqB_fn, hr0_eq] at hp2a_leaf1 hp2a_leaf1_other hp2a_sem hp2a_r25 hp2a_r26 hp2a_r27 hp2a_r28 hp2a_r29 hp2a_rowge30 hp2a_reads hp2a_t1sub hp2a_Hev
  rw [hc2_eq] at hp2a_leaf1 hp2a_sem
  rw [← hevsP2a] at hp2a_leaf1 hp2a_leaf1_other hp2a_sem hp2a_r25 hp2a_r26 hp2a_r27 hp2a_r28 hp2a_r29 hp2a_rowge30 hp2a_reads hp2a_t1sub hp2a_Hev
  rw [hp2b_eqB] at hp2b_leaf2 hp2b_leaf2_other hp2b_r30 hp2b_r31 hp2b_rowge32 hp2b_reads hp2b_t2sub hp2b_Hev
  rw [hv_eq] at hp2b_leaf2 hp2b_r30 hp2b_r31
  rw [← hevsP2b] at hp2b_leaf2 hp2b_leaf2_other hp2b_r30 hp2b_r31 hp2b_rowge32 hp2b_reads hp2b_t2sub hp2b_Hev
  let evs2b := ((evPre :: evsP1) ++ evsP2a) ++ evsP2b
  let evsPre33 := evs2b ++ evs32
  let c2w := c2Rule (Pf 2)
  let vw := vRule (Pf 30)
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
    rw [hevs32]; exact plainOpenRowProg_reads_sound pub H _ 32 _
  have hreads_pre33 : ∀ kv ∈ (evsPre33.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv.2 = H kv.1 :=
    reads_sound_append (reads_sound_append (reads_sound_append (reads_sound_cons hpre_reads hp1_reads) hp2a_reads) hp2b_reads) hreads_r32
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
  have hSamp_pre33 : ∀ H' : Bytes → State,
      (∀ kv ∈ (evsPre33.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub), H' kv.1 = H kv.1) →
      ∀ i < 33,
        (eval H (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2 =
        (eval H' (LiteralByteSampler.samp i (Pf i) (rowMsg [] B i (Pf i))).toProgram).2 := by
    intro H' hag i hi
    by_cases h2 : i < 2
    · exact hp1_Hev H' (fun kv hkv => hag kv (hmem_p1 kv hkv)) i h2
    · by_cases h30 : i < 30
      · exact hp2a_Hev H' (fun kv hkv => hag kv (hmem_p2a kv hkv)) i (by omega) h30
      · by_cases h32 : i < 32
        · exact hp2b_Hev H' (fun kv hkv => hag kv (hmem_p2b kv hkv)) i (by omega) h32
        · have hi32 : i = 32 := by omega
          subst hi32
          have hHev32 := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H' (Pf 32)
            32 (by omega) (by omega) (by omega) (by omega) (rowMsg [] B 32 (Pf 32))
            (OpeningRecordCodec.message (row := .rho) ())
            (by rw [hrow32]; rfl) _ (openRow_frame_bytes .rho _)
          have hpeq : eval H' (plainOpenRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 32)))
              32 (OpeningRecordCodec.encodePayload .rho ())) =
              eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (Pf 32)))
              32 (OpeningRecordCodec.encodePayload .rho ())) := by
            apply eval_congr_log H H'; intro kv hkv; apply hag kv
            change kv ∈ ((evs2b ++ evs32).flatMap SEvent.erase).flatMap _
            rw [List.flatMap_append, List.flatMap_append, List.mem_append]; right
            rw [hevs32]
            simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil,
              List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase,
              eventReadsNode] at hkv ⊢
            exact hkv
          rw [← hHev32, hpeq, hrep32, chalAt, msgAt]
  have hreads_r33 : ∀ kv ∈ (evs33.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv.2 = H kv.1 := by
    rw [hevs33]; exact plainOpenRowProg_reads_sound pub H _ 33 _
  have hreads_fin : ∀ kv ∈ (evsFin.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv.2 = H kv.1 := by
    rw [hevsFin]; exact finalRowsProg_reads_sound pub F U H 34 6 _
  have hreads_all : ∀ kv ∈ (evsAll.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv.2 = H kv.1 :=
    reads_sound_append (reads_sound_append hreads_pre33 hreads_r33) hreads_fin
  let H_all := oracleOfEvents AspisRR.RoundKS23.node pub (evsAll.flatMap SEvent.erase)
  have hHall : ∀ kv ∈ (evsAll.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      H_all kv.1 = H kv.1 :=
    fun kv hkv => oracleOfEvents_eq_of_sound pub H (evsAll.flatMap SEvent.erase) hreads_all kv.1 ⟨kv.2, hkv⟩
  have hmem_pre33 : ∀ kv ∈ (evsPre33.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub),
      kv ∈ (evsAll.flatMap SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub) := by
    intro kv hkv
    change kv ∈ (((evsPre33 ++ evs33) ++ evsFin).flatMap SEvent.erase).flatMap _
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      List.mem_append, List.mem_append]
    exact Or.inl (Or.inl hkv)
  have hpreLen : pre.length = 55431 := HonestStoredRun.preCertificate_length ..
  have hparsePre : HonestParse pre sem := honest_parse r0 o.row30.1
    (spC semRule r0 c1w c2Rule openRule vRule H pub)
    o.row25 o.row26 o.row27
    (HonestStoredOpening.inactive o) (HonestStoredOpening.polynomials o)
    (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2
  have hp_wire : p.wire = storedOf pre H pub F U B :=
    packed_wire_eq_storedOf H pub semRule r0 c1w c2Rule openRule vRule rand.salts q n0 n1 n2 F U
  have hPf_stored : ∀ n, prefixOf (storedOf pre H pub F U B) H pub (finalStep F U B) n =
      prefixOf (S0 pre) H pub (finalStep F U B) n :=
    prefix_storedOf pre sem hpreLen hparsePre H pub F U B
  let msgAt_rec : Nat → LiteralTranscript.Message := fun i =>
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
    else .payload rhoMsg
  have hmsgAt_eq_pf : msgAt_rec = pf :=
    msgAt_rec_eq_proofOf H pub semRule r0 c1w c2Rule openRule vRule pre sem hpreLen hparsePre F U
  have hPf_all33 : prefixOf [] H_all pub (fun i _ => msgAt_rec i) 33 = Pf 33 :=
    pf_all33_eq pre H H_all pub F U B msgAt_rec hmsgAt_eq_pf hPf_stored
      (fun i hi => hSamp_pre33 H_all (fun kv hkv => hHall kv (hmem_pre33 kv hkv)) i hi)
  have hPf_all40 : prefixOf p.wire H_all pub (fun i _ => msgAt_rec i) 40 =
      prefixOf p.wire H pub (finalStep F U B) 40 :=
    pf_all40_eq pre p.wire H H_all pub F U B msgAt_rec hpreLen hparsePre hp_wire hmsgAt_eq_pf
      hPf_stored
      (fun i hi => hSamp_pre33 H_all (fun kv hkv => hHall kv (hmem_pre33 kv hkv)) i hi)
      (Pf 33) rfl ab33 rfl evs33 evsFin hevs33 hevsFin
      (fun kv hkv => hHall kv (by
        change kv ∈ (((evsPre33 ++ evs33) ++ evsFin).flatMap SEvent.erase).flatMap _
        rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
          List.mem_append, List.mem_append]
        exact Or.inl (Or.inr hkv)))
      (fun kv hkv => hHall kv (by
        change kv ∈ (((evsPre33 ++ evs33) ++ evsFin).flatMap SEvent.erase).flatMap _
        rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
          List.mem_append]
        exact Or.inr hkv))
  have hn0_all : merkleN0 AspisRR.RoundKS23.node H_all c1D c2D vD rand.salts q = n0 := by
    apply merkleN0_congr H_all H c1D c2D vD rand.salts q
    intro l hl j hj
    exact layerN_eq_of_commitTree_reads AspisRR.RoundKS23.node pub H H_all ⟨k, 0⟩ .C1 0x71
      _ (rand.salts 0) (fun kv hkv => hHall kv (hmem_pre33 kv (hmem_p1 kv (hp1_t0sub kv hkv)))) l hl j hj
  have hn1_all : merkleN1 AspisRR.RoundKS23.node H_all c1D c2D vD rand.salts q = n1 := by
    apply merkleN1_congr H_all H c1D c2D vD rand.salts q
    intro l hl j hj
    exact layerN_eq_of_commitTree_reads AspisRR.RoundKS23.node pub H H_all ⟨k, 1⟩ .C2 0xf1
      _ (rand.salts 1) (fun kv hkv => hHall kv (hmem_pre33 kv (hmem_p2a kv (hp2a_t1sub kv hkv)))) l hl j hj
  have hn2_all : merkleN2 AspisRR.RoundKS23.node H_all c1D c2D vD rand.salts q = n2 := by
    apply merkleN2_congr H_all H c1D c2D vD rand.salts q
    intro l hl j hj
    exact layerN_eq_of_commitTree_reads AspisRR.RoundKS23.node pub H H_all ⟨k, 2⟩ .folded 0x72
      _ (rand.salts 2) (fun kv hkv => hHall kv (hmem_pre33 kv (hmem_p2b kv (hp2b_t2sub kv hkv)))) l hl j hj
  have hopen_def : ∀ P, openRule P = openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
      (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P := fun _ => rfl
  have hsem_def : ∀ P, semRule P = semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C rand.gCol dCol reg sorted padQ checks
      (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts) P := fun _ => rfl
  exact reconstruct_of_phases slicer pub coins evPre evsP1 evsP2a evsP2b
    evs32 evs33 evsFin k r0 c1w c2w vw (semOf Pf semRule)
    (semRuleOfRoot1_row0 sw.pubR sw.sp sw.hsem sw.pc
      C rand.gCol dCol reg sorted padQ checks _ (Pf 0))
    (oOf Pf openRule) pairs q
    hpre_k hpre_noStart hpre_noLeaf hpre_noRow
    hp1_start hp1_leaf0 hp1_leaf0_other hp1_row1 hp1_rowge2
    hp2a_leaf1 hp2a_leaf1_other
    (fun row hrow h2 => by
      rw [show ∀ Pf' semR, semOf Pf' semR ⟨row, hrow⟩ = semR (Pf' row) ⟨row, hrow⟩ from fun _ _ => rfl, hsem_def]
      exact hp2a_sem row hrow h2)
    (by rw [show ∀ Pf' openR, (oOf Pf' openR).row25 = (openR (Pf' 25)).row25 from fun _ _ => rfl, hopen_def]; exact hp2a_r25)
    (by rw [show ∀ Pf' openR, (oOf Pf' openR).row26 = (openR (Pf' 26)).row26 from fun _ _ => rfl, hopen_def]; exact hp2a_r26)
    (by rw [show ∀ Pf' openR, (oOf Pf' openR).row27 = (openR (Pf' 27)).row27 from fun _ _ => rfl, hopen_def]; exact hp2a_r27)
    (by rw [show ∀ Pf' openR, (oOf Pf' openR).row28 = (openR (Pf' 28)).row28 from fun _ _ => rfl, hopen_def]; exact hp2a_r28)
    (by rw [show ∀ Pf' openR, (oOf Pf' openR).row29 = (openR (Pf' 29)).row29 from fun _ _ => rfl, hopen_def]; exact hp2a_r29)
    hp2a_rowge30
    hp2b_leaf2
    (by rw [show ∀ Pf' openR, (oOf Pf' openR).row30 = (openR (Pf' 30)).row30 from fun _ _ => rfl, hopen_def]; exact hp2b_r30)
    (by rw [show ∀ Pf' openR, (oOf Pf' openR).row31 = (openR (Pf' 31)).row31 from fun _ _ => rfl, hopen_def]; exact hp2b_r31)
    hp2b_rowge32
    (fun b => by rw [hevs32]; exact plainOpenRowProg_findRow_ne pub H _ 32 (34 + b.val) _ (by omega))
    (fun b => by rw [hevs33]; exact plainOpenRowProg_findRow_ne pub H _ 33 (34 + b.val) _ (by omega))
    (fun b => by
      rw [hevsFin]
      have hfh := finalRowsProg_findRow_hit pub H (S0 pre) F U B 34 6 (34 + b.val)
        (by omega) (by omega) (by have := b.isLt; omega) (by omega)
      have hsub : 34 + b.val - 34 = b.val := by omega
      rw [hsub] at hfh
      rw [claimsRow_frame_bytes, AspisR33.claimsPayload_length]
      exact hfh)
    evsAll rfl (by rw [hPf_all33]; exact hq33)
    n0 n1 n2 hn0_all hn1_all hn2_all
    pf hmsgAt_eq_pf
    p rfl
    (prefixOf p.wire H pub (finalStep F U B) 40)
    hPf_all40

end AspisRefine.HonestConcreteCompleteW17
end
