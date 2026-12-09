import AspisHonestConcretePhase3MidW17
import AspisHonestConcretePhase3Pre33W17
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

/-- Phase 3 evaluation lemma: when `OffPole` holds and `¬ Row31Refused`, `wAttempt` evaluates to
`if quickGuardsW17 tr p q then .accepted evsAll aud ⟨pub, pf, p.wire⟩ else .rejected evsAll aud`
for the canonical query tuple `q` and stored wire `p` of the W14/W15 causal run. -/
theorem wAttempt_phase3_eval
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
    let out := (eval H (wAttempt slicer pub w coins k)).2
    HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) →
    (href : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1) →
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
    ∃ evsAll aud,
      out = if quickGuardsW17 tr p q then .accepted evsAll aud ⟨pub, pf, p.wire⟩
            else .rejected evsAll aud := by
  intro rand sw T reg sched sorted checks C dCol padQ c1w r0 c2Rule vRule semRule openRule B Pf lam chi out
    hpole href q hq33 c1D c2D vD n0 n1 n2 pre sem o rhoV data F U pairs p pf tr
  have hp1 := phase1_spec pub H k sw checks C rand.gCol dCol reg sorted padQ rand.salts
    (fun P => root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts) openRule vRule
  rcases hp1 with ⟨hp1_r0, hp1_P2, hp1_lam, hp1_chi, _, _, _, _, _, _, _, _⟩
  set evPre := (eval H (prefixProg pub k rand.maskNonce)).2.2.2 with hevPre_def
  set p1Res := (eval H (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts)).2 with hp1_def
  have hout_p1 : out =
      let evs1 := evPre :: p1Res.2.2.2.2
      let aud : CompleteV2.Attempt CompilationW15 :=
        ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
      if ¬ HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) then
        .rejected evs1 aud
      else
        (eval H (bind (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2)) fun p2a =>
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
    dsimp only [out]
    have hp1_tuple : p1Res = (r0, Pf 2, lam, chi, p1Res.2.2.2.2) :=
      prod5_eq p1Res hp1_r0 hp1_P2 hp1_lam hp1_chi
    exact wAttempt_phase1_step slicer x w pub htag hpubW hw H coins k
      r0 (Pf 2) lam chi p1Res.2.2.2.2 hp1_tuple
  have hp2a := phase2a_spec pub H k sw checks C rand.gCol dCol reg sorted padQ rand.salts
    (fun P => root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) vRule
  rcases hp2a with ⟨hp2a_r1, hp2a_c2w, hp2a_P30, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hp2b := phase2b_spec pub H k C rand.gCol dCol reg sorted padQ rand.salts semRule r0 c1w c2Rule
  rcases hp2b with ⟨hp2b_r2, hp2b_vw, hp2b_P32, hp2b_ch31, _, _, _, _, _, _, _, _⟩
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
  rw [hp2a_eqB, hr0_eq] at hp2a_r1 hp2a_c2w hp2a_P30
  rw [hp2b_eqB] at hp2b_r2 hp2b_vw hp2b_P32 hp2b_ch31
  set p2aRes := (eval H (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2))).2 with hp2a_def
  set p2bRes := (eval H (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts (Pf 30))).2 with hp2b_def
  set evs2b := ((evPre :: p1Res.2.2.2.2) ++ p2aRes.2.2.2) ++ p2bRes.2.2.2.2 with hevs2b_def
  set aud : CompleteV2.Attempt CompilationW15 :=
    ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
  let c2w := c2Rule (Pf 2)
  let vw := vRule (Pf 30)
  let r1 := root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 c2w) rand.salts
  let r2 := root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded vw) rand.salts
  have hout_p2b : out =
      (eval H (wAttemptPhase3 slicer pub coins sw checks C rand.gCol dCol
        reg sorted padQ rand.salts r0 r1 r2 c2w vw (Pf 32) evs2b aud)).2 := by
    have hp2a_tuple : p2aRes = (r1, c2w, Pf 30, p2aRes.2.2.2) :=
      prod4_eq p2aRes hp2a_r1 hp2a_c2w hp2a_P30
    have hp2b_tuple : p2bRes = (r2, vw, Pf 32, chalAt [] H pub B 31, p2bRes.2.2.2.2) :=
      prod5_eq p2bRes hp2b_r2 hp2b_vw hp2b_P32 hp2b_ch31
    have hstep : out =
        if CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 then .rejected evs2b aud
        else (eval H (wAttemptPhase3 slicer pub coins sw checks C rand.gCol dCol
          reg sorted padQ rand.salts r0 r1 r2 c2w vw (Pf 32) evs2b aud)).2 := by
      rw [hout_p1]
      simp only [hpole, not_true_eq_false, ↓reduceIte]
      exact wAttempt_phase2_step slicer pub H coins k sw checks C
        rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2) (evPre :: p1Res.2.2.2.2) aud
        r1 c2w (Pf 30) p2aRes.2.2.2 hp2a_tuple
        r2 vw (Pf 32) (chalAt [] H pub B 31) p2bRes.2.2.2.2 hp2b_tuple
    rw [hstep, ite_eq_right href]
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
  obtain ⟨hpre_eq, hsemC_eq, ho_eq, hrhoV, hdata_eq⟩ :=
    wAttempt_phase3_pre33 slicer x w pub hw H coins k q
      evPre p1Res.2.2.2.2 p2aRes.2.2.2 p2bRes.2.2.2.2 res32.2
      (by rw [hevPre_def]) (by rw [hp1_def]) (by rw [hp2a_def]) (by rw [hp2b_def]) (by rw [hres32_def])
  rw [← hevs2b_def] at hpre_eq hsemC_eq ho_eq hdata_eq
  have hP34 : (Pf 33).ext (AspisR33.derived33 (S0 pre) (Pf 33))
      (chalAt (S0 pre) H pub (finalStep F U B) 33) =
      prefixOf (S0 pre) H pub (finalStep F U B) 34 :=
    prefix_34_S0 (S0 pre) H pub F U B
  obtain ⟨evs33, P40, evsFin, hres33, hfinRes, hrec⟩ :=
    wAttempt_phase3_hrec slicer x w pub hw H coins k q hq33
      evPre p1Res.2.2.2.2 p2aRes.2.2.2 p2bRes.2.2.2.2 res32.2
      (by rw [hevPre_def]) (by rw [hp1_def]) (by rw [hp2a_def]) (by rw [hp2b_def])
      (by rw [hres32_def])
  rw [← hevs2b_def] at hrec
  refine ⟨(evs2b ++ res32.2) ++ evs33 ++ evsFin, aud, ?_⟩
  rw [hout_p2b]
  exact wAttemptPhase3_eval_step slicer pub H coins sw checks C
    rand.gCol dCol reg sorted padQ rand.salts r0 r1 r2 c2w vw (Pf 32) evs2b aud
    (chalAt [] H pub B 32) res32.2 (prod_eq_of_fst res32 _ hrep32)
    (Pf 33) hP33 q hq33 pre sem o rhoV hpre_eq hsemC_eq ho_eq hrhoV hdata_eq
    (chalAt (S0 pre) H pub (finalStep F U B) 33) evs33 hres33
    (prefixOf (S0 pre) H pub (finalStep F U B) 34) hP34
    P40 evsFin hfinRes
    ⟨pub, pf, p.wire⟩ tr p hrec

end AspisRefine.HonestConcreteCompleteW17
end
