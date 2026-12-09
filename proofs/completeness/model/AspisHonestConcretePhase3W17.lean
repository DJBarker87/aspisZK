import AspisHonestConcretePhase3EvalW17

/-! W17, part 5c (2 December 2026): `wAttempt_causal_spec` and `wAttempt_accepts` (Goal 2:
`hAcc` with NO acceptance hypothesis), combining `wAttempt_phase3_eval` with
`explicit_accept_ks23`. -/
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
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings
attribute [local instance] Classical.propDecidable

theorem wAttempt_causal_spec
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
    (∀ evs aud inp, out = .accepted evs aud inp → Accepts D H inp) ∧
    (HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) →
     ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 →
     (∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q ∧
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
       let tr := LiteralTranscript.erasePrefix (prefixOf p.wire H pub (finalStep F U B) 40)
       quickGuardsW17 tr p q = true) →
     ∃ evs aud inp, out = .accepted evs aud inp) ∧
    ((∃ evs aud, out = .rejected evs aud) ↔
     ¬ HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) ∨
     CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 ∨
     ∀ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q →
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
       let tr := LiteralTranscript.erasePrefix (prefixOf p.wire H pub (finalStep F U B) 40)
       quickGuardsW17 tr p q = false) := by
  intro rand sw T reg sched sorted checks C dCol padQ c1w r0 c2Rule vRule semRule openRule B Pf lam chi out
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
  by_cases hpole : HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T)
  · by_cases href : CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1
    · have hp2a := phase2a_spec pub H k sw checks C rand.gCol dCol reg sorted padQ rand.salts
        (fun P => root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) vRule
      rcases hp2a with ⟨hp2a_r1, hp2a_c2w, hp2a_P30, _, _, _, _, _, _, _, _, _, _, _, _⟩
      have hp2b := phase2b_spec pub H k C rand.gCol dCol reg sorted padQ rand.salts semRule r0 c1w c2Rule
      rcases hp2b with ⟨hp2b_r2, hp2b_vw, hp2b_P32, hp2b_ch31, _, _, _, _, _, _, _, _⟩
      set p2aRes := (eval H (wAttemptPhase2a pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2))).2
      set p2bRes := (eval H (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts (Pf 30))).2
      set evs2b := ((evPre :: p1Res.2.2.2.2) ++ p2aRes.2.2.2) ++ p2bRes.2.2.2.2 with hevs2b_def
      set aud : CompleteV2.Attempt CompilationW15 :=
        ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
      have hp2a_tuple : p2aRes = (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule (Pf 2))) rand.salts,
          c2Rule (Pf 2), Pf 30, p2aRes.2.2.2) :=
        prod4_eq p2aRes hp2a_r1 hp2a_c2w hp2a_P30
      have hp2b_tuple : p2bRes = (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule (Pf 30))) rand.salts,
          vRule (Pf 30), Pf 32, chalAt [] H pub B 31, p2bRes.2.2.2.2) :=
        prod5_eq p2bRes hp2b_r2 hp2b_vw hp2b_P32 hp2b_ch31
      have hout_rej : out = .rejected evs2b aud := by
        rw [hout_p1]
        simp only [hpole, not_true_eq_false, ↓reduceIte]
        rw [wAttempt_phase2_step slicer pub H coins k sw checks C
          rand.gCol dCol reg sorted padQ rand.salts r0 (Pf 2) (evPre :: p1Res.2.2.2.2) aud
          _ _ (Pf 30) p2aRes.2.2.2 hp2a_tuple
          _ _ (Pf 32) (chalAt [] H pub B 31) p2bRes.2.2.2.2 hp2b_tuple, ite_eq_left href]
      rw [hout_rej]
      refine ⟨(fun _ _ _ h => nomatch h), (fun _ hnot _ => absurd href hnot),
        ⟨(fun _ => Or.inr (Or.inl href)), (fun _ => ⟨evs2b, aud, rfl⟩)⟩⟩
    · let E : LiteralByteProtocol.Extractor := fun _ _ => none
      have hqEx := queries_ok D E [] H pub B 40 (by omega) _
        (baseC_31 semRule r0 c1w c2Rule openRule vRule _) href
      let q := Classical.choose hqEx
      have hqSpec : OraclePortSelectedDraft.queries (AspisOneTx.take33 (erased D E [] H pub B 40)) = some q :=
        Classical.choose_spec hqEx
      have hq33 : OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q := by
        rw [← take33_erased_eq D E [] H pub B]; exact hqSpec
      obtain ⟨evsAll, aud, hout_p3⟩ :=
        wAttempt_phase3_eval D slicer x w pub htag hpubW hw H coins k hpole href q hq33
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
        rw [← hB_exp]; exact hpole
      have href_exp : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B_exp 31).1 := by
        rw [← hB_exp]; exact href
      have hAccW15 : Accepts D H ⟨pub, pf, p.wire⟩ :=
        accepts_of_explicit_congr D H pub r0 c1w c2Rule vRule rand.salts semRule semRule_exp
          openRule openRule_exp hsem_eq_exp hopen_eq_exp href href_exp
          (explicit_accept_ks23 x w hw pub htag hpubW H D rand
            hpole_exp href_exp)
      refine ⟨?_, ?_, ?_⟩
      · intro evs' aud' inp' hacc
        dsimp only [out] at hacc
        rw [hout_p3] at hacc
        by_cases hqg : quickGuardsW17 tr p q = true
        · rw [ite_eq_left hqg] at hacc
          rw [← accepted_inp_eq hacc]; exact hAccW15
        · rw [ite_eq_right hqg] at hacc; cases hacc
      · intro _ _ ⟨q', hq', hqg'⟩
        have hqq : q' = q := Option.some.inj (hq'.symm.trans hq33)
        subst hqq
        dsimp only [out]
        rw [hout_p3, ite_eq_left hqg']
        exact ⟨evsAll, aud, ⟨pub, pf, p.wire⟩, rfl⟩
      · constructor
        · intro ⟨evs', aud', hrej⟩
          dsimp only [out] at hrej
          rw [hout_p3] at hrej
          by_cases hqg : quickGuardsW17 tr p q = true
          · rw [ite_eq_left hqg] at hrej; cases hrej
          · right; right; intro q' hq'
            have hqq : q' = q := Option.some.inj (hq'.symm.trans hq33)
            subst hqq
            exact Bool.eq_false_iff.mpr hqg
        · intro hdisj
          rcases hdisj with hnp | hr31 | hqgAll
          · exact absurd hpole hnp
          · exact absurd hr31 href
          · have hqgf := hqgAll q hq33
            dsimp only [out]
            rw [hout_p3, hqgf]
            exact ⟨evsAll, aud, rfl⟩
  · rw [hout_p1, ite_eq_left hpole]
    refine ⟨(fun _ _ _ h => nomatch h), (fun h => absurd h hpole),
      ⟨(fun _ => Or.inl hpole), (fun _ => ⟨_, _, rfl⟩)⟩⟩

/-- Goal 2 (`hAcc` with NO acceptance hypothesis): whenever `wAttempt` returns `.accepted evs aud inp`,
`Accepts D H inp` holds. -/
theorem wAttempt_accepts
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Nat)
    (evs : List SEvent) (aud : CompleteV2.Attempt CompilationW15) (inp : Input)
    (hacc : (eval H (wAttempt slicer pub w coins k)).2 =
      .accepted evs aud inp) :
    Accepts D H inp :=
  (wAttempt_causal_spec D slicer x w pub htag hpubW hw H coins k).1
    evs aud inp hacc

end AspisRefine.HonestConcreteCompleteW17
end
