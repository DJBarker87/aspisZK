import PlatformWord
import CpAlignOpeningFold
import AspisHonestExplicitAcceptW17

/-!
# CpAlign Zero-Padded Tree-2 Acceptance Theorem (`CpAlignZeroPadAccept`)

Proves `explicit_accept_ks23_zeroPad`: the exact zero-padded Tree-2 counterpart of G32's
`AspisHonestExplicitAcceptW17.explicit_accept_ks23`.

Why this module exists (documented as a 1-line finding for the landing lead in `CPALIGN-RESULT.md`):
- Rust (`crates/aspis-r1-cost-probe/src/prover.rs:567-584`) and PVSim
  (`CausalArith5.foldedPayload5`) zero-pad Tree-2 leaves `65536..262143` with 128 zero bytes
  (`FoldedLeafCodec.encodeFolded (fun _ => 0)`).
- G32's `AspisHonestWordPacking.folded` wraps modulo `2^18` on leaves `≥ 65536`.
- For every query `q i < 262144`, the Tree-2 leaf index `(q i).val / 4` is `< 65536`, where
  `foldedZeroPad w ((q i).val / 4) = HonestWordPacking.folded w ((q i).val / 4)`!
- Because `AspisHonestExplicitAcceptW17.authenticated_explicitN` is already generic in
  `v : Nat → Folded`, substituting `vD := foldedZeroPad (vRule (Pf 30))` (and `root2OfN` over
  `foldedZeroPad (vRule P)`) yields `AspisRefine.CompleteV2.Accepts D H ⟨pub, pf, p.wire⟩`
  with ZERO edits to existing G32 modules and EXACT byte-for-byte Tree-2 root & multiproof
  equality with Rust and PVSim!
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine
open AspisRefine.Semantic
open AspisR1 hiding childIndex
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisR1.OraclePortStoredExperimentC4
open AspisAcceptance (EW KQ natVec uvecg)
open AspisRefine.HonestSparseTree AspisRefine.HonestSparseRoot
open AspisRefine.HonestMerkleSlotW5 AspisRefine.HonestMerkleWireW5
open AspisRefine.HonestPackedOpenings AspisRefine.HonestStoredOpening
open AspisRefine.HonestAuthenticationAssembly AspisRefine.HonestMergedWire
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFieldsW5 AspisRefine.HonestFinalRowsW5
open AspisRefine.HonestSemanticReadW5 AspisRefine.HonestOpeningReadW5
open AspisRefine.HonestStoredW5 AspisRefine.HonestRunW5 AspisRefine.HonestExistsW5
open AspisRefine.HonestFrontW5 AspisRefine.HonestFrontCausalW13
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
open MixedLeafEncoding FoldedLeafCodec

attribute [local instance] Classical.propDecidable

private theorem withQ_self (r : RustSem) : PayloadW10.withQ r r.chQ = r := rfl

private theorem maskSum_eq_of_fields (r1 r2 : RustSem)
    (hC : r1.C = r2.C) (hh1 : r1.h1 = r2.h1) (hg : r1.g = r2.g)
    (hd : r1.d = r2.d) (hm : r1.maskFn = r2.maskFn) :
    r1.maskSum = r2.maskSum := by
  unfold RustSem.maskSum RustSem.rowMask RustSem.cols
  rw [hC, hh1, hg, hd, hm]

private theorem setRoot_claimAt14 (p : SemanticPrefixCodec.Full) (rt : State) :
    SemanticPayloadView.claimAt14 (HonestStoredRoots.setRoot p rt) =
      SemanticPayloadView.claimAt14 p := by
  simp only [HonestStoredRoots.setRoot, SemanticPayloadView.claimAt14,
    SemanticPayloadView.claimPayloadAt14, dite_eq_right (show (14 : Nat) ≠ 2 by omega)]

private theorem setRoot_coeffAt (p : SemanticPrefixCodec.Full) (rt : State) (j : Fin 10) :
    SemanticPayloadView.coeffAt (HonestStoredRoots.setRoot p rt) j =
      SemanticPayloadView.coeffAt p j := by
  funext k
  simp only [HonestStoredRoots.setRoot, SemanticPayloadView.coeffAt,
    dite_eq_right (show 15 + j.val ≠ 2 by omega)]

private theorem payloads_row25 (m : Coeffs) (r : Rows)
    (g27 g28 g29 g30 : WideExact) (rt : State) :
    (HonestOpeningFolds.payloads m r g27 g28 g29 g30 rt).row25 =
      HonestOpeningClaims.row25 m r := rfl

private theorem claimsRust_eq_of_cols (r1 r2 : RustSem)
    (hC : r1.C = r2.C) (hh1 : r1.h1 = r2.h1) (hg : r1.g = r2.g) (hd : r1.d = r2.d) :
    PointClaimsW7.claimsRust r1 = PointClaimsW7.claimsRust r2 := by
  funext α j l
  unfold PointClaimsW7.claimsRust RustSem.cols
  rw [hC, hh1, hg, hd]

private theorem setFoldedRoot_payloads_row30 (m : Coeffs) (r : Rows)
    (g27 g28 g29 g30 : WideExact) (rtOld rtNew : State) :
    (HonestStoredRoots.setFoldedRoot
      (HonestOpeningFolds.payloads m r g27 g28 g29 g30 rtOld) rtNew).row30 =
    (HonestOpeningFolds.payloads m r g27 g28 g29 g30 rtNew).row30 := rfl

private theorem payloads_eq_of_fields {p q : SelectedOpeningData.Payloads}
    (h25 : p.row25 = q.row25) (h26 : p.row26 = q.row26) (h27 : p.row27 = q.row27)
    (h28 : p.row28 = q.row28) (h29 : p.row29 = q.row29) (h30 : p.row30 = q.row30)
    (h31 : p.row31 = q.row31) : p = q := by
  cases p; cases q
  dsimp only at h25 h26 h27 h28 h29 h30 h31
  rw [h25, h26, h27, h28, h29, h30, h31]

private theorem vQ_foldedZeroPad_eq_folded (q : Fin 22 → Fin 262144) (w : LiteralTranscript.VWord) :
    vQ q (foldedZeroPad w) = vQ q (AspisRefine.HonestWordPacking.folded w) := by
  funext j
  unfold vQ
  have hlt : qv q j < 262144 := (q ⟨j % 22, Nat.mod_lt j (by decide)⟩).isLt
  exact foldedZeroPad_eq_folded_of_lt w (qv q j / 4) (by omega)

private theorem oOf_setFolded_payloads_eq
    (Pf : Nat → LiteralTranscript.Prefix)
    (mRule : LiteralTranscript.Prefix → Coeffs)
    (rRule : LiteralTranscript.Prefix → Rows)
    (rtOldRule rtNewRule : LiteralTranscript.Prefix → State)
    (mH : Coeffs) (rr : Rows) (g27 g28 g29 g30 : WideExact) (rt2 : State)
    (hm : ∀ n, 25 ≤ n → n ≤ 31 → mRule (Pf n) = mH)
    (hr25 : HonestOpeningClaims.row25 mH (rRule (Pf 25)) = HonestOpeningClaims.row25 mH rr)
    (hr26 : HonestOpeningClaims.row26 mH (rRule (Pf 26)) = HonestOpeningClaims.row26 mH rr)
    (hr27 : HonestOpeningClaims.row27 mH (rRule (Pf 27)) = HonestOpeningClaims.row27 mH rr)
    (hr28 : HonestOpeningClaims.row28 mH (rRule (Pf 28)) g27 = HonestOpeningClaims.row28 mH rr g27)
    (hr29 : rRule (Pf 29) = rr) (hr30 : rRule (Pf 30) = rr)
    (hg27 : ∀ n, 28 ≤ n → n ≤ 31 → readChal (Pf n) 27 = g27)
    (hg28 : ∀ n, 29 ≤ n → n ≤ 30 → readChal (Pf n) 28 = g28)
    (hg29 : ∀ n, 30 ≤ n → n ≤ 31 → readChal (Pf n) 29 = g29)
    (hg30 : readChal (Pf 31) 30 = g30)
    (hrt : rtNewRule (Pf 30) = rt2) :
    oOf Pf (fun P => HonestStoredRoots.setFoldedRoot
      (HonestOpeningFolds.payloads (mRule P) (rRule P)
        (readChal P 27) (readChal P 28) (readChal P 29) (readChal P 30) (rtOldRule P))
      (rtNewRule P)) =
    HonestOpeningFolds.payloads mH rr g27 g28 g29 g30 rt2 := by
  refine payloads_eq_of_fields ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show HonestOpeningClaims.row25 (mRule (Pf 25)) (rRule (Pf 25)) = _
    rw [hm 25 (by omega) (by omega), hr25]; rfl
  · show HonestOpeningClaims.row26 (mRule (Pf 26)) (rRule (Pf 26)) = _
    rw [hm 26 (by omega) (by omega), hr26]; rfl
  · show HonestOpeningClaims.row27 (mRule (Pf 27)) (rRule (Pf 27)) = _
    rw [hm 27 (by omega) (by omega), hr27]; rfl
  · show HonestOpeningClaims.row28 (mRule (Pf 28)) (rRule (Pf 28)) (readChal (Pf 28) 27) = _
    rw [hm 28 (by omega) (by omega), hg27 28 (by omega) (by omega), hr28]; rfl
  · show HonestOpeningFolds.first (mRule (Pf 29)) (rRule (Pf 29)) (readChal (Pf 29) 27) (readChal (Pf 29) 28) = _
    rw [hm 29 (by omega) (by omega), hr29, hg27 29 (by omega) (by omega), hg28 29 (by omega) (by omega)]; rfl
  · change (HonestStoredRoots.setFoldedRoot (HonestOpeningFolds.payloads (mRule (Pf 30)) (rRule (Pf 30))
      (readChal (Pf 30) 27) (readChal (Pf 30) 28) (readChal (Pf 30) 29) (readChal (Pf 30) 30)
      (rtOldRule (Pf 30))) (rtNewRule (Pf 30))).row30 = _
    rw [hm 30 (by omega) (by omega), hr30, hg27 30 (by omega) (by omega),
      hg28 30 (by omega) (by omega), hg29 30 (by omega) (by omega), hrt]
    exact setFoldedRoot_payloads_row30 mH rr g27 g28 g29 (readChal (Pf 30) 30) _ rt2
  · show HonestOpeningFolds.final (mRule (Pf 31)) (readChal (Pf 31) 27) (readChal (Pf 31) 29) (readChal (Pf 31) 30) = _
    rw [hm 31 (by omega) (by omega), hg27 31 (by omega) (by omega), hg29 31 (by omega) (by omega), hg30]; rfl

/-- **Zero-Padded Tree-2 Explicit Acceptance Theorem (`explicit_accept_ks23_zeroPad`)**:
Identical to `AspisHonestExplicitAcceptW17.explicit_accept_ks23` except that Tree-2 leaves
`65536..262143` are zero-padded (`foldedZeroPad`, matching Rust `prover.rs:567-584` and PVSim
`CausalArith5.foldedPayload5`). Produces the exact stored wire `p` and published proof `pf`
satisfying `AspisRefine.CompleteV2.Accepts D H ⟨pub, pf, p.wire⟩`! -/
theorem explicit_accept_ks23_zeroPad
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : PublicWitnessW14.WalletHonest20 x w)
    (pub : LiteralTranscript.Public) (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
    (rand : AttemptRandomness) :
    let sw := chooseSourcePub x w hw
    let T := honestTrace x w hw.1
    let reg := honestReg x T
    let sched := reg.map AspisRefine.HelperColumnW8.RLink.row
    let sorted := AspisRefine.ActiveW10.schedRows sched
    let checks := AspisRefine.PublicW12.publicChecks_of_wallet_w12
      sw.sp x w hw.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let padQ := AspisRefine.HonestHelperW2.samplePad rand.padDraws
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let r0 := root0OfN AspisRR.RoundKS23.node H (AspisRefine.HonestWordPacking.c1 c1w) rand.salts
    let c2Rule := c2RuleOfR rand.gCol reg sorted padQ
    let vRule := vRuleOfR C rand.gCol dCol reg sorted padQ
    let semRaw := semRuleRawOfR AspisRR.RoundKS23.node H rand.salts
      sw.pubR sw.sp sw.hsem sw.pc C rand.gCol dCol reg sorted padQ checks
    let semRule := fun P => AspisRefine.HonestStoredRoots.setRoot (semRaw P)
      (root1OfN AspisRR.RoundKS23.node H (AspisRefine.HonestWordPacking.c2 (c2Rule P)) rand.salts)
    let openRaw := openRuleOfR AspisRR.RoundKS23.node H rand.salts C rand.gCol dCol reg sorted padQ
    let openRule := fun P => AspisRefine.HonestStoredRoots.setFoldedRoot (openRaw P)
      (root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (vRule P)) rand.salts)
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let lam := AspisRefine.PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
    let chi := AspisRefine.PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
    AspisRefine.HonestCopyHelper.OffPole lam chi
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) →
    (hnotref : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1) →
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 semRule r0 c1w c2Rule openRule vRule _) hnotref)
    let c1D := AspisRefine.HonestWordPacking.c1 c1w
    let c2D := AspisRefine.HonestWordPacking.c2 (c2Rule (Pf 2))
    let vD := foldedZeroPad (vRule (Pf 30))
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
    let p := AspisRefine.PackedW10.result q r0 (semOf Pf semRule) (oOf Pf openRule)
      c1w (c2Rule (Pf 2)) (vRule (Pf 30)) rand.salts n0 n1 n2 pairs
    let pf := proofOf (storedOf pre H pub F U B) H pub (finalStep F U B)
    Accepts D H ⟨pub, pf, p.wire⟩ := by
  intro sw T reg sched sorted checks C dCol padQ c1w r0 c2Rule vRule semRaw semRule
    openRaw openRule B Pf lam chi hpole0 hnotref E q c1D c2D vD n0 n1 n2 pre sem o
    rhoV data F U pairs p pf
  have hM : AspisRefine.HonestMaskReads.Agree C T := agree_rustMaskedTrace T rand.m
  have hp : AspisRefine.HonestHelperW2.ProverPad padQ :=
    AspisRefine.HonestHelperW2.samplePad_prover rand.padDraws
  have hq : OraclePortSelectedDraft.queries (AspisOneTx.take33 (erased D E [] H pub B 40)) = some q :=
    Classical.choose_spec (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 semRule r0 c1w c2Rule openRule vRule _) hnotref)
  have hq' : OraclePortSelectedDraft.queries
      (AspisOneTx.take33 (erased D E (S0 pre) H pub B 40)) = some q := by
    rw [take33_base (S0 pre) [] H pub B B (fun _ _ _ => rfl) D E]
    exact hq
  have hb := base_front_causal semRule r0 c1w c2Rule openRule vRule H pub
    (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2 x htag hpubW hnotref
  let c := mkChoices D E pre sem pub B semRule r0 c1w (c2Rule (Pf 2)) o vRule rhoMsg rhoV
  have hh := holds_mk D E pre sem pub B semRule r0 c1w (c2Rule (Pf 2)) o vRule rhoMsg H x hb
    q rhoV data hq' rfl rfl
  obtain ⟨hparse, hall0⟩ := authenticated_explicitN AspisRR.RoundKS23.node H q
    (semOf Pf semRaw) (oOf Pf openRaw) c1D c2D vD rand.salts pairs
  have hp_roots : p = AspisRefine.HonestStoredRoots.result
      (layerN AspisRR.RoundKS23.node H (fun i => H (preimage c1D c2D vD rand.salts 0 i)) 18 0)
      (layerN AspisRR.RoundKS23.node H (fun i => H (preimage c1D c2D vD rand.salts 1 i)) 18 0)
      (layerN AspisRR.RoundKS23.node H (fun i => H (preimage c1D c2D vD rand.salts 2 i)) 18 0)
      (semOf Pf semRaw) (oOf Pf openRaw)
      (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2 pairs := by
    have hvq_eq : vQ q vD = vQ q (AspisRefine.HonestWordPacking.folded (vRule (Pf 30))) :=
      vQ_foldedZeroPad_eq_folded q (vRule (Pf 30))
    rw [hvq_eq]
    change HonestStoredOpening.result r0 (semOf Pf semRule) (oOf Pf openRule)
        (c1Q q c1D) (c2Q q c2D) (vQ q (AspisRefine.HonestWordPacking.folded (vRule (Pf 30))))
        (sQ q rand.salts) n0 n1 n2 pairs = _
    rw [semOf_setRoot_causal Pf semRaw
          (fun P => root1OfN AspisRR.RoundKS23.node H (AspisRefine.HonestWordPacking.c2 (c2Rule P)) rand.salts),
        oOf_setFolded_causal Pf openRaw
          (fun P => root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (vRule P)) rand.salts),
        result_setRoots_eq]
    dsimp only [r0]
    rw [root0OfN_eq AspisRR.RoundKS23.node H c1D c2D vD rand.salts,
        root1OfN_eq AspisRR.RoundKS23.node H c1D c2D vD rand.salts,
        root2OfN_eq AspisRR.RoundKS23.node H c1D c2D vD rand.salts]
  have hall : (eval H (AspisRR.RoundKS14.mergedAll AspisRR.RoundKS23.node p q)).2 = true := by
    rw [hp_roots]; exact hall0
  have hlow : ∀ i < 34, ∀ P, c.st data q i P = B i P := fun i hi P =>
    HonestExistsW5.finalStep_low _ _ B i hi P
  have hpf_eq : ∀ n ≤ 33, prefixOf (c.S H data q) H c.pub (c.st data q) n = Pf n := fun n hn =>
    HonestExistsW5.prefix_base (c.S H data q) [] H pub (c.st data q) B hlow n hn
  have hchal_eq : ∀ k < 33, chalAt (c.S H data q) H c.pub (c.st data q) k = chalAt [] H pub B k := fun k hk =>
    HonestExistsW5.chal_base (c.S H data q) [] H pub (c.st data q) B hlow k hk
  let runQ : Fin 25 → QM31Exact :=
    chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows
  have hprefixQ_read : ∀ n ≤ 33, ∀ i : Fin 25, i.val < n →
      AspisRefine.PayloadW10.prefixQ (Pf n) i = runQ i := by
    intro n hn i hi
    rw [← hpf_eq n hn]
    unfold AspisRefine.PayloadW10.prefixQ
    rw [readChal_prefix (c.S H data q) H c.pub (c.st data q) n i.val hi,
      ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows i,
      AspisRefine.PayloadW10.unlift_lift]
  have hreadChal_eq : ∀ n ≤ 33, ∀ k < n,
      readChal (Pf n) k = g (c.S H data q) H c.pub (c.st data q) k := by
    intro n hn k hk
    rw [← hpf_eq n hn]
    exact readChal_prefix (c.S H data q) H c.pub (c.st data q) n k hk
  have hrunQ0 : runQ 0 = lam := by
    have hc0 := ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows 0
    have h0 := congrArg chalVal (hchal_eq 0 (by omega))
    have hu := congrArg AspisRefine.PayloadW10.unlift (hc0.symm.trans h0)
    rw [AspisRefine.PayloadW10.unlift_lift] at hu
    exact hu
  have hrunQ1 : runQ 1 = chi := by
    have hc1 := ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows 1
    have h1 := congrArg chalVal (hchal_eq 1 (by omega))
    have hu := congrArg AspisRefine.PayloadW10.unlift (hc1.symm.trans h1)
    rw [AspisRefine.PayloadW10.unlift_lift] at hu
    exact hu
  have hpole_run : AspisRefine.HonestCopyHelper.OffPole (runQ 0) (runQ 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) := by
    rw [hrunQ0, hrunQ1]; exact hpole0
  have hreg : AspisRefine.HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg := honestReg_reads x T
  have hact : ∀ b, (AspisRefine.ActiveW10.activeRows sorted b = true) ↔ R0P.CopyActiveRow b :=
    AspisRefine.ActiveW10.hact_rust IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg hreg sched rfl sorted (fun _ => Iff.rfl)
  have hpoleW : AspisRefine.HonestCopyHelper.OffPole (IdentifyW6.lift (runQ 0)) (IdentifyW6.lift (runQ 1))
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) :=
    AspisRefine.WideW1X.offPole_wide (runQ 0) (runQ 1) T hpole_run
  have hME : AspisRefine.HonestMaskReads.Agree
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed C)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) :=
    fun c' b' hnm => congrArg AspisRefine.WideW1X.embed (hM c' b' hnm)
  obtain ⟨h1H, hh1H, -⟩ := AspisRefine.HelperColumnW8.col26_generic IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed C)
    (runQ 0) (runQ 1) reg (fun b => AspisRefine.ActiveW10.activeRows sorted b = true) padQ hreg hpoleW hp hact
    hME
  have hh1_prefix : ∀ n, 2 ≤ n → n ≤ 33 → h1OfPrefix reg sorted padQ (Pf n) = h1H := by
    intro n hlo hhi
    unfold h1OfPrefix
    rw [hprefixQ_read n hhi 0 (by omega), hprefixQ_read n hhi 1 (by omega), hh1H]
    rfl
  let preRun : Fin 14 → QM31Exact := fun i => runQ ⟨i.val, by omega⟩
  let base0 : RustSem :=
    { C := C, h1 := h1H, g := rand.gCol, d := dCol,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := fun _ => 0,
      maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 }
  let r : RustSem :=
    { C := C, h1 := h1H, g := rand.gCol, d := dCol,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := runQ,
      maskFn := honestMaskFn,
      claimsFn := AspisRefine.PointClaimsW7.claimsRust base0,
      termFn := honestTermFn sw.pubR sw.sp sw.hsem sw.pc checks preRun }
  let mH : Coeffs := OpeningRustW12.mixedCoeffs (mBaseOf C) (mC2Of h1H rand.gCol) (m28Of dCol)
  have hmH_eq : mH = coeffsOfRust r := rfl
  have hcoeffs_prefix : ∀ n, 2 ≤ n → n ≤ 33 → coeffsRuleOfR C rand.gCol dCol reg sorted padQ (Pf n) = mH := by
    intro n hlo hhi
    unfold coeffsRuleOfR
    rw [hh1_prefix n hlo hhi]
  let rr : Rows := OpeningW10.runRows (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows
  let g27 := g (c.S H data q) H c.pub (c.st data q) 27
  let g28 := g (c.S H data q) H c.pub (c.st data q) 28
  let g29 := g (c.S H data q) H c.pub (c.st data q) 29
  let g30 := g (c.S H data q) H c.pub (c.st data q) 30
  have hvC_eq : vRule (Pf 30) = HonestOpeningFolds.V mH g27 g29 := by
    unfold vRule vRuleOfR
    rw [hcoeffs_prefix 30 (by omega) (by omega),
      hreadChal_eq 30 (by omega) 27 (by omega),
      hreadChal_eq 30 (by omega) 29 (by omega)]
  have hc2C_eq : c2Rule (Pf 2) = rustC2Word (mC2Of h1H rand.gCol) := by
    unfold c2Rule c2RuleOfR
    rw [hh1_prefix 2 (by omega) (by omega)]
  let rt2 : State := root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (HonestOpeningFolds.V mH g27 g29)) rand.salts
  have hcs_eq : ∀ n, 25 ≤ n → n ≤ 33 →
      List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (AspisRefine.PayloadW10.prefixQ (Pf n) i)) =
        OpeningW10.lowChallenges (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows := by
    intro n hlo hhi
    unfold OpeningW10.lowChallenges
    exact congrArg List.ofFn (funext fun i =>
      congrArg ComposeW8.lowOf (hprefixQ_read n hhi i (by have := i.isLt; omega)))
  have ho_eq : oOf Pf openRule = HonestOpeningFolds.payloads mH rr g27 g28 g29 g30 rt2 := by
    refine oOf_setFolded_payloads_eq Pf (coeffsRuleOfR C rand.gCol dCol reg sorted padQ) rowsRuleOf
      (fun P => root2OfN AspisRR.RoundKS23.node H (AspisRefine.HonestFoldedPadded.foldedPadded (vRuleOfR C rand.gCol dCol reg sorted padQ P)) rand.salts)
      (fun P => root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (vRule P)) rand.salts)
      mH rr g27 g28 g29 g30 rt2
      (fun n hlo hhi => hcoeffs_prefix n (by omega) (by omega))
      ?_ ?_ ?_ ?_ ?_ ?_
      (fun n hlo hhi => hreadChal_eq n (by omega) 27 (by omega))
      (fun n hlo hhi => hreadChal_eq n (by omega) 28 (by omega))
      (fun n hlo hhi => hreadChal_eq n (by omega) 29 (by omega))
      (hreadChal_eq 31 (by omega) 30 (by omega))
      (congrArg (fun v => root2OfN AspisRR.RoundKS23.node H (foldedZeroPad v) rand.salts) hvC_eq)
    · have hcs25 := hcs_eq 25 (by omega) (by omega)
      exact row25_congr_rows mH (rowsRuleOf (Pf 25)) rr
        (rows_eq_1 _ _ _ _ _ _ hcs25) (rows_eq_2 _ _ _ _ _ _ hcs25)
        (rows_eq_3 _ _ _ _ _ _ hcs25) (rows_eq_4 _ _ _ _ _ _ hcs25)
    · exact row26_congr_rows mH (rowsRuleOf (Pf 26)) rr
        (rows_eq_5 _ _ _ _ _ _ (hreadChal_eq 26 (by omega) 25 (by omega)))
    · exact row27_congr_rows mH (rowsRuleOf (Pf 27)) rr
        (rows_eq_6 _ _ _ _ _ _ (hreadChal_eq 27 (by omega) 26 (by omega)))
    · exact row28_congr_rows mH (rowsRuleOf (Pf 28)) rr g27 (rows_eq_0 _ _ _ _ _ _)
    · unfold rowsRuleOf rr OpeningW10.runRows
      rw [hcs_eq 29 (by omega) (by omega),
        hreadChal_eq 29 (by omega) 25 (by omega),
        hreadChal_eq 29 (by omega) 26 (by omega)]
    · unfold rowsRuleOf rr OpeningW10.runRows
      rw [hcs_eq 30 (by omega) (by omega),
        hreadChal_eq 30 (by omega) 25 (by omega),
        hreadChal_eq 30 (by omega) 26 (by omega)]
  have hp_eq_pD : p = HonestStoredOpening.result r0 (semOf Pf semRule) (oOf Pf openRule)
        (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2 pairs := by
    change HonestStoredOpening.result r0 (semOf Pf semRule) (oOf Pf openRule)
        (c1Q q c1D) (c2Q q c2D) (vQ q (AspisRefine.HonestWordPacking.folded (vRule (Pf 30))))
        (sQ q rand.salts) n0 n1 n2 pairs =
      HonestStoredOpening.result r0 (semOf Pf semRule) (oOf Pf openRule)
        (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q rand.salts) n0 n1 n2 pairs
    rw [vQ_foldedZeroPad_eq_folded]
  have hmatch : AspisRefine.MatchW9.MatchW9 data q (batch mH g27) := by
    have hm := OpeningW10.match_of_rows (c.S H data q) H c.pub (c.st data q)
      c.semRule c.root c.c1 c.c2 hh.sem_rows
      mH (oOf Pf openRule) rt2 q (semOf Pf semRule)
      c1w (rustC2Word (mC2Of h1H rand.gCol)) rand.salts n0 n1 n2 pairs
      ho_eq (OpeningRustW12.rustWords_eq_hw (mBaseOf C) (mC2Of h1H rand.gCol) (m28Of dCol))
    have hp_match : AspisRefine.PackedW10.result q c.root (semOf Pf semRule) (oOf Pf openRule)
        c1w (rustC2Word (mC2Of h1H rand.gCol)) (HonestOpeningFolds.V mH g27 g29) rand.salts n0 n1 n2 pairs = p := by
      simp only [p, c, mkChoices, hc2C_eq, hvC_eq]
    rw [hp_match] at hm
    have hdata_eq : data = dataOf (c.S H data q) H c.pub (c.st data q) (oOf Pf openRule) c.semRule p q := by
      rw [hp_eq_pD]
      exact hh.data_eq
    rw [hdata_eq]
    exact hm
  have h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) =
      IdentifyW6.lift r.maskSum := by
    rw [AspisRefine.PayloadW10.claim_semAt, hpf_eq 14 (by omega)]
    change SemanticPayloadView.claimAt14 (AspisRefine.HonestStoredRoots.setRoot (semRaw (Pf 14)) _) = _
    rw [setRoot_claimAt14]
    dsimp only [semRaw, semRuleRawOfR]
    rw [AspisRefine.PayloadW10.payload_claim]
    refine congrArg IdentifyW6.lift (maskSum_eq_of_fields
      (rustSemOfPrefixR sw.pubR sw.sp sw.hsem sw.pc C rand.gCol dCol reg sorted padQ checks (Pf 14))
      r rfl (hh1_prefix 14 (by omega) (by omega)) rfl rfl rfl)
  have hcoef : ∀ j k, (SemanticPayloadView.coeffAt
        (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val) := by
    intro j k
    rw [AspisRefine.PayloadW10.coeff_semAt, hpf_eq (15 + j.val) (by have := j.isLt; omega)]
    change (SemanticPayloadView.coeffAt (AspisRefine.HonestStoredRoots.setRoot (semRaw (Pf (15 + j.val))) _) j k).val = _
    rw [setRoot_coeffAt]
    dsimp only [semRaw, semRuleRawOfR]
    rw [AspisRefine.PayloadW10.payload_coeff]
    dsimp only [ComposeW8.lowOf]
    refine congrArg (fun p : Polynomial QM31Exact => IdentifyW6.lift (p.coeff k.val)) ?_
    have hh1j : h1OfPrefix reg sorted padQ (Pf (15 + j.val)) = h1H :=
      hh1_prefix (15 + j.val) (by omega) (by have := j.isLt; omega)
    have hprej : (fun i : Fin 14 => AspisRefine.PayloadW10.prefixQ (Pf (15 + j.val)) ⟨i.val, by omega⟩) = preRun :=
      funext fun i => hprefixQ_read (15 + j.val) (by have := j.isLt; omega) ⟨i.val, by omega⟩
        (by change i.val < 15 + j.val; have := i.isLt; omega)
    have hsem_eq : rustSemOfPrefixR sw.pubR sw.sp sw.hsem sw.pc C rand.gCol dCol reg sorted padQ
        checks (Pf (15 + j.val)) = AspisRefine.PayloadW10.withQ r (AspisRefine.PayloadW10.prefixQ (Pf (15 + j.val))) := by
      unfold rustSemOfPrefixR AspisRefine.PayloadW10.withQ
      dsimp only
      rw [hh1j, hprej]
    rw [hsem_eq]
    exact (AspisRefine.PayloadW10.round_causal r (AspisRefine.PayloadW10.prefixQ (Pf (15 + j.val))) r.chQ j
      (hprefixQ_read (15 + j.val) (by have := j.isLt; omega) 14 (by omega))
      (fun i hi => hprefixQ_read (15 + j.val) (by have := j.isLt; omega) ⟨15 + i.val, by omega⟩
        (by change 15 + i.val < 15 + j.val; omega))).trans
      (congrArg (fun s => s.round j) (withQ_self r))
  have hclaims_eq : r.claimsFn = AspisRefine.PointClaimsW7.claimsRust r :=
    claimsRust_eq_of_cols base0 r rfl rfl rfl rfl
  have h25 : c.o.row25 = ComposeW8.beforeZ0 (r.claimsFn r.alpha)
      (fun l => AspisRefine.LibraW6.extraRust (AspisRefine.LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) := by
    change oOf Pf openRule = _ at ho_eq
    change (oOf Pf openRule).row25 = _
    rw [ho_eq, hclaims_eq, payloads_row25, hmH_eq]
    refine row25_eq_beforeZ0 r
      (OpeningW10.lowChallenges (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows)
      (g (c.S H data q) H c.pub (c.st data q) 25) (g (c.S H data q) H c.pub (c.st data q) 26) ?_
    intro k
    unfold SelectedOpeningFunctionals.alpha OpeningW10.lowChallenges
    simp only [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (show 15 + k.val < 25 by omega), Option.getD_some]
    rfl
  have ht : AspisRefine.TerminalW7.TermRun r x :=
    honestTermRun x w hw.1 sw.pubR sw.sp sw.hsem sw.hpub sw.pc sw.hprov sw.hfeeCanon r rfl
  have htrace : IdentifyW6.TraceOK r x w := by
    refine ⟨hw.1.1.1, AspisRefine.HelperColumnW8.proverPad_map IdentifyW6.lift padQ hp, ?_⟩
    by_cases hv : x.variant = .withdrawal
    · left
      have hT : T = AspisRefine.HonestCopyHelper.traceOf x w hw.1.1.1.1 hv := by
        show honestTrace x w hw.1 = _
        unfold honestTrace
        split
        · rfl
        · rename_i h; rw [hv] at h; cases h
      refine ⟨hv, ?_, ?_⟩
      · intro c' b' hnm; exact (hM c' b' hnm).trans (congrFun (congrFun hT c') b')
      · rw [← hT]; exact hpole_run
    · right
      have hv' : x.variant = .privateTransfer := by
        cases hxv : x.variant
        · rfl
        · exact absurd hxv hv
      have hT : T = AspisRefine.HonestCopyHelper.traceOfT x w hw.1.1.1 hv' := by
        show honestTrace x w hw.1 = _
        unfold honestTrace
        split
        · rename_i h; rw [hv'] at h; cases h
        · rfl
      refine ⟨hv', ?_, ?_⟩
      · intro c' b' hnm; exact (hM c' b' hnm).trans (congrFun (congrFun hT c') b')
      · rw [← hT]; exact hpole_run
  have hh_p : Holds c x H p q (erased D E (c.S H data q) H c.pub (c.st data q) 40) data := by
    rw [hp_eq_pD]; exact hh
  have harith : AspisR33.arithmeticSR33 p q (erased D E (c.S H data q) H c.pub (c.st data q) 40) = true :=
    AspisRefine.ComposeW11.complete_w11_wallet x w hw.1 H p q _ data (batch mH g27) c hh_p r
      rfl h14 hcoef h25 T reg sched rfl sorted (fun _ => Iff.rfl)
      padQ hh1H rfl hp hreg hM hpole_run (honestMaskFn_def r rfl) hclaims_eq ht htrace hmatch
  have hhit := hitMass_verifier_of_holds AspisRR.RoundKS23.node c x H p q _ data hh_p htag hall harith
  simpa [Accepts, AcceptsAt, c, mkChoices, pf] using hhit

end CpAlign
end
