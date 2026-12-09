import AspisHonestOpeningCausalW14

/-! W15, part 1 (2 December 2026): Universal public-input completeness (`Goal 2`).

In `AspisHonestOpeningCausalW14`, `CompleteConclusion` existentially produces a single
canonical `pub : LiteralTranscript.Public` via `HonestNonVacuousW5.exists_public`.
However, `holds_authenticated_packed_causalN` and the entire W14 causal proof only use
`htag : pub.tag = 2` and `hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x`.

This module:
1. Defines `CompleteConclusionForPub` taking any `pub : LiteralTranscript.Public` as a parameter.
2. Proves `complete_w15_wallet_node_for_pub` for every `pub` with `pub.tag = 2` and
   `SemanticPublicWire.parsePublic pub.pubBytes = some x` (no `HonestNonVacuousW5.exists_public`).
3. Instantiates at `AspisRR.RoundKS23.node` (`complete_w15_wallet_ks23_for_pub`),
   Rust-shaped randomness (`complete_w15_wallet_rust_random_for_pub`), and
   `AspisRR.RoundKS14.oldNode` (`complete_w15_wallet_oldNode_for_pub`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningCausalW15
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4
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
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Predicate packaging the W15 honest-run acceptance conclusion for an ARBITRARY
public record `pub` (with `pub.tag = 2` and `parsePublic pub.pubBytes = some x`),
Merkle node layout `node`, prover randomness `(C, gCol, dCol, padQ, s)`, and oracle `H`. -/
def CompleteConclusionForPub (node : AspisRR.RoundKS14.Node)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletHonest20 x w) (pub : LiteralTranscript.Public)
    (H : Bytes → State) (s : Nat → Nat → State)
    (D : LiteralByteProtocol.Decoder)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol padQ : Fin 1024 → QM31Exact) : Prop :=
  let T := honestTrace x w hw.1
  let reg := honestReg x T
  let sched := reg.map HelperColumnW8.RLink.row
  let sorted := ActiveW10.schedRows sched
  let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
  let r0 := root0OfN node H (HonestWordPacking.c1 c1w) s
  let c2Rule := c2RuleOfR gCol reg sorted padQ
  let vRule := vRuleOfR C gCol dCol reg sorted padQ
  ∃ (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full),
    let openRule := fun P => HonestStoredRoots.setFoldedRoot
      (openRuleOfR node H s C gCol dCol reg sorted padQ P)
      (root2OfN node H (HonestFoldedPadded.foldedPadded (vRule P)) s)
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
    let chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
    HonestCopyHelper.OffPole lam chi
        (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) →
    ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
      (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW)
      (c : Choices),
      c.pub = pub ∧
      Holds c x H p q tr data ∧
      MatchW9.MatchW9 data q q0 ∧
      AspisOneTx.parseSummed p.wire = some p ∧
      (eval H (AspisRR.RoundKS14.mergedAll node p q)).2 = true ∧
      AspisR33.arithmeticSR33 p q tr = true ∧
      (∀ m, (eval H (AspisRR.RoundKS14.decision node p.wire tr m)).2 = true) ∧
      (eval H (AspisR33.HitMass.verifier D (AspisRR.RoundKS14.decision node)
        ⟨pub, proofOf (c.S H data q) H pub (c.st data q), p.wire⟩)).2 = true

section UniversalPub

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
    SemanticPayloadView.claimPayloadAt14, dif_neg (show (14 : Nat) ≠ 2 by omega)]

private theorem setRoot_coeffAt (p : SemanticPrefixCodec.Full) (rt : State) (j : Fin 10) :
    SemanticPayloadView.coeffAt (HonestStoredRoots.setRoot p rt) j =
      SemanticPayloadView.coeffAt p j := by
  funext k
  simp only [HonestStoredRoots.setRoot, SemanticPayloadView.coeffAt,
    dif_neg (show 15 + j.val ≠ 2 by omega)]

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
    second m r g27 g28 g29 rtNew := rfl

private theorem payloads_eq_of_fields {p q : SelectedOpeningData.Payloads}
    (h25 : p.row25 = q.row25) (h26 : p.row26 = q.row26) (h27 : p.row27 = q.row27)
    (h28 : p.row28 = q.row28) (h29 : p.row29 = q.row29) (h30 : p.row30 = q.row30)
    (h31 : p.row31 = q.row31) : p = q := by
  cases p; cases q
  dsimp only at h25 h26 h27 h28 h29 h30 h31
  rw [h25, h26, h27, h28, h29, h30, h31]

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
  · show first (mRule (Pf 29)) (rRule (Pf 29)) (readChal (Pf 29) 27) (readChal (Pf 29) 28) = _
    rw [hm 29 (by omega) (by omega), hr29, hg27 29 (by omega) (by omega), hg28 29 (by omega) (by omega)]; rfl
  · change (HonestStoredRoots.setFoldedRoot (HonestOpeningFolds.payloads (mRule (Pf 30)) (rRule (Pf 30))
      (readChal (Pf 30) 27) (readChal (Pf 30) 28) (readChal (Pf 30) 29) (readChal (Pf 30) 30)
      (rtOldRule (Pf 30))) (rtNewRule (Pf 30))).row30 = _
    rw [hm 30 (by omega) (by omega), hr30, hg27 30 (by omega) (by omega),
      hg28 30 (by omega) (by omega), hg29 30 (by omega) (by omega), hrt]
    exact setFoldedRoot_payloads_row30 mH rr g27 g28 g29 (readChal (Pf 30) 30) _ rt2
  · show final (mRule (Pf 31)) (readChal (Pf 31) 27) (readChal (Pf 31) 29) (readChal (Pf 31) 30) = _
    rw [hm 31 (by omega) (by omega), hg27 31 (by omega) (by omega), hg29 31 (by omega) (by omega), hg30]; rfl

variable (node : AspisRR.RoundKS14.Node)
variable (H : Bytes → State) (s : Nat → Nat → State)

/-- Main W15 per-attempt completeness theorem for EVERY `pub : LiteralTranscript.Public`
satisfying `pub.tag = 2` and `SemanticPublicWire.parsePublic pub.pubBytes = some x`. -/
theorem complete_w15_wallet_node_for_pub
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletHonest20 x w)
    (pub : LiteralTranscript.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (C : R0P.Trace HonestSpend.M31)
    (hM : HonestMaskReads.Agree C (honestTrace x w hw.1))
    (gCol dCol : Fin 1024 → QM31Exact)
    (padQ : Fin 1024 → QM31Exact)
    (hp : HonestHelperW2.ProverPad padQ) :
    CompleteConclusionForPub node x w hw pub H s D C gCol dCol padQ := by
  unfold CompleteConclusionForPub
  dsimp only
  obtain ⟨pubR, sp, hsem, hpub, pc, hprov, hfeeCanon⟩ := sourcePublic_of_wallet20 x w hw
  let T := honestTrace x w hw.1
  let reg := honestReg x T
  let sched := reg.map HelperColumnW8.RLink.row
  let sorted := ActiveW10.schedRows sched
  let checks := PublicW12.publicChecks_of_wallet_w12 sp x w hw.1 hpub pc hprov hfeeCanon
  let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
  let r0 := root0OfN node H (HonestWordPacking.c1 c1w) s
  let c2Rule := c2RuleOfR gCol reg sorted padQ
  let vRule := vRuleOfR C gCol dCol reg sorted padQ
  let semRaw := semRuleRawOfR node H s pubR sp hsem pc C gCol dCol reg sorted padQ checks
  let semRule := fun P => HonestStoredRoots.setRoot (semRaw P)
    (root1OfN node H (HonestWordPacking.c2 (c2Rule P)) s)
  let openRaw := openRuleOfR node H s C gCol dCol reg sorted padQ
  let openRule := fun P => HonestStoredRoots.setFoldedRoot (openRaw P)
    (root2OfN node H (HonestFoldedPadded.foldedPadded (vRule P)) s)
  let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  refine ⟨semRule, ?_⟩
  intro hpole0 hnotref
  let Pf := prefixOf [] H pub B
  obtain ⟨n0, n1, n2, pairs, q, tr, data, c, hh, hc_D, hc_pub, hc_base, hc_sem, hc_root, hc_c1, hc_c2,
    hc_o, hc_v, hparse, hall⟩ :=
    holds_authenticated_packed_causalN node D E x H pub htag hpubW semRaw c1w c2Rule openRaw vRule s hnotref
  set p := PackedW10.result q r0 (semOf Pf semRule) (oOf Pf openRule)
    c1w (c2Rule (Pf 2)) (vRule (Pf 30)) s n0 n1 n2 pairs
  have hlow : ∀ i < 34, ∀ P, c.st data q i P = B i P := fun i hi P =>
    (HonestExistsW5.finalStep_low _ _ c.base i hi P).trans (congrFun (congrFun hc_base i) P)
  have hpf_eq : ∀ n ≤ 33, prefixOf (c.S H data q) H c.pub (c.st data q) n = Pf n := by
    intro n hn
    rw [hc_pub]
    exact HonestExistsW5.prefix_base (c.S H data q) [] H pub (c.st data q) B hlow n hn
  have hchal_eq : ∀ k < 33, chalAt (c.S H data q) H c.pub (c.st data q) k = chalAt [] H pub B k := by
    intro k hk
    rw [hc_pub]
    exact HonestExistsW5.chal_base (c.S H data q) [] H pub (c.st data q) B hlow k hk
  let runQ : Fin 25 → QM31Exact :=
    chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows
  have hprefixQ_read : ∀ n ≤ 33, ∀ i : Fin 25, i.val < n →
      PayloadW10.prefixQ (Pf n) i = runQ i := by
    intro n hn i hi
    rw [← hpf_eq n hn]
    unfold PayloadW10.prefixQ
    rw [readChal_prefix (c.S H data q) H c.pub (c.st data q) n i.val hi,
      ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows i,
      PayloadW10.unlift_lift]
  have hreadChal_eq : ∀ n ≤ 33, ∀ k < n,
      readChal (Pf n) k = g (c.S H data q) H c.pub (c.st data q) k := by
    intro n hn k hk
    rw [← hpf_eq n hn]
    exact readChal_prefix (c.S H data q) H c.pub (c.st data q) n k hk
  have hrunQ0 : runQ 0 = PayloadW10.unlift (chalVal (chalAt [] H pub B 0)) := by
    have hc0 := ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows 0
    have h0 := congrArg chalVal (hchal_eq 0 (by omega))
    have hu := congrArg PayloadW10.unlift (hc0.symm.trans h0)
    rw [PayloadW10.unlift_lift] at hu
    exact hu
  have hrunQ1 : runQ 1 = PayloadW10.unlift (chalVal (chalAt [] H pub B 1)) := by
    have hc1 := ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows 1
    have h1 := congrArg chalVal (hchal_eq 1 (by omega))
    have hu := congrArg PayloadW10.unlift (hc1.symm.trans h1)
    rw [PayloadW10.unlift_lift] at hu
    exact hu
  have hpole_run : HonestCopyHelper.OffPole (runQ 0) (runQ 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T) := by
    rw [hrunQ0, hrunQ1]; exact hpole0
  have hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg := honestReg_reads x T
  have hact : ∀ b, (ActiveW10.activeRows sorted b = true) ↔ R0P.CopyActiveRow b :=
    ActiveW10.hact_rust IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg hreg sched rfl sorted (fun _ => Iff.rfl)
  have hpoleW : HonestCopyHelper.OffPole (IdentifyW6.lift (runQ 0)) (IdentifyW6.lift (runQ 1))
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) :=
    AspisRefine.WideW1X.offPole_wide (runQ 0) (runQ 1) T hpole_run
  have hME : HonestMaskReads.Agree
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed C)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) :=
    fun c' b' hnm => congrArg AspisRefine.WideW1X.embed (hM c' b' hnm)
  obtain ⟨h1H, hh1H, -⟩ := HelperColumnW8.col26_generic IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T)
    (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed C)
    (runQ 0) (runQ 1) reg (fun b => ActiveW10.activeRows sorted b = true) padQ hreg hpoleW hp hact
    hME
  have hh1_prefix : ∀ n, 2 ≤ n → n ≤ 33 → h1OfPrefix reg sorted padQ (Pf n) = h1H := by
    intro n hlo hhi
    unfold h1OfPrefix
    rw [hprefixQ_read n hhi 0 (by omega), hprefixQ_read n hhi 1 (by omega), hh1H]
    rfl
  let preRun : Fin 14 → QM31Exact := fun i => runQ ⟨i.val, by omega⟩
  let base0 : RustSem :=
    { C := C, h1 := h1H, g := gCol, d := dCol,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := fun _ => 0,
      maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 }
  let r : RustSem :=
    { C := C, h1 := h1H, g := gCol, d := dCol,
      pad := fun b => IdentifyW6.lift (padQ b), chQ := runQ,
      maskFn := honestMaskFn,
      claimsFn := PointClaimsW7.claimsRust base0,
      termFn := honestTermFn pubR sp hsem pc checks preRun }
  let mH : Coeffs := OpeningRustW12.mixedCoeffs (mBaseOf C) (mC2Of h1H gCol) (m28Of dCol)
  have hmH_eq : mH = coeffsOfRust r := rfl
  have hcoeffs_prefix : ∀ n, 2 ≤ n → n ≤ 33 → coeffsRuleOfR C gCol dCol reg sorted padQ (Pf n) = mH := by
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
  have hc2C_eq : c2Rule (Pf 2) = rustC2Word (mC2Of h1H gCol) := by
    unfold c2Rule c2RuleOfR
    rw [hh1_prefix 2 (by omega) (by omega)]
  let rt2 : State := root2OfN node H (HonestFoldedPadded.foldedPadded (HonestOpeningFolds.V mH g27 g29)) s
  have hcs_eq : ∀ n, 25 ≤ n → n ≤ 33 →
      List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf n) i)) =
        OpeningW10.lowChallenges (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows := by
    intro n hlo hhi
    unfold OpeningW10.lowChallenges
    exact congrArg List.ofFn (funext fun i =>
      congrArg ComposeW8.lowOf (hprefixQ_read n hhi i (by have := i.isLt; omega)))
  have ho_eq : oOf Pf openRule = HonestOpeningFolds.payloads mH rr g27 g28 g29 g30 rt2 := by
    refine oOf_setFolded_payloads_eq Pf (coeffsRuleOfR C gCol dCol reg sorted padQ) rowsRuleOf
      (fun P => root2OfN node H (HonestFoldedPadded.foldedPadded (vRuleOfR C gCol dCol reg sorted padQ P)) s)
      (fun P => root2OfN node H (HonestFoldedPadded.foldedPadded (vRule P)) s)
      mH rr g27 g28 g29 g30 rt2
      (fun n hlo hhi => hcoeffs_prefix n (by omega) (by omega))
      ?_ ?_ ?_ ?_ ?_ ?_
      (fun n hlo hhi => hreadChal_eq n (by omega) 27 (by omega))
      (fun n hlo hhi => hreadChal_eq n (by omega) 28 (by omega))
      (fun n hlo hhi => hreadChal_eq n (by omega) 29 (by omega))
      (hreadChal_eq 31 (by omega) 30 (by omega))
      (congrArg (fun v => root2OfN node H (HonestFoldedPadded.foldedPadded v) s) hvC_eq)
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
  have hmatch : MatchW9.MatchW9 data q (batch mH g27) := by
    have hm := OpeningW10.match_of_rows (c.S H data q) H c.pub (c.st data q)
      c.semRule c.root c.c1 c.c2 hh.sem_rows
      mH (oOf Pf openRule) rt2 q (semOf Pf semRule)
      c1w (rustC2Word (mC2Of h1H gCol)) s n0 n1 n2 pairs
      ho_eq (OpeningRustW12.rustWords_eq_hw (mBaseOf C) (mC2Of h1H gCol) (m28Of dCol))
    have hp_match : PackedW10.result q c.root (semOf Pf semRule) (oOf Pf openRule)
        c1w (rustC2Word (mC2Of h1H gCol)) (HonestOpeningFolds.V mH g27 g29) s n0 n1 n2 pairs = p := by
      simp only [p, hc_root, hc2C_eq, hvC_eq]
      rfl
    rw [hp_match] at hm
    have hdata_eq : data = dataOf (c.S H data q) H c.pub (c.st data q) (oOf Pf openRule) c.semRule p q := by
      rw [← hc_o]
      exact hh.data_eq
    rw [hdata_eq]
    exact hm
  have h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) =
      IdentifyW6.lift r.maskSum := by
    rw [PayloadW10.claim_semAt, hc_sem, hpf_eq 14 (by omega), setRoot_claimAt14]
    dsimp only [semRaw, semRuleRawOfR]
    rw [PayloadW10.payload_claim]
    refine congrArg IdentifyW6.lift (maskSum_eq_of_fields
      (rustSemOfPrefixR pubR sp hsem pc C gCol dCol reg sorted padQ checks (Pf 14))
      r rfl (hh1_prefix 14 (by omega) (by omega)) rfl rfl rfl)
  have hcoef : ∀ j k, (SemanticPayloadView.coeffAt
        (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val) := by
    intro j k
    rw [PayloadW10.coeff_semAt, hc_sem, hpf_eq (15 + j.val) (by have := j.isLt; omega),
      setRoot_coeffAt]
    dsimp only [semRaw, semRuleRawOfR]
    rw [PayloadW10.payload_coeff]
    dsimp only [ComposeW8.lowOf]
    refine congrArg (fun p : Polynomial QM31Exact => IdentifyW6.lift (p.coeff k.val)) ?_
    have hh1j : h1OfPrefix reg sorted padQ (Pf (15 + j.val)) = h1H :=
      hh1_prefix (15 + j.val) (by omega) (by have := j.isLt; omega)
    have hprej : (fun i : Fin 14 => PayloadW10.prefixQ (Pf (15 + j.val)) ⟨i.val, by omega⟩) = preRun :=
      funext fun i => hprefixQ_read (15 + j.val) (by have := j.isLt; omega) ⟨i.val, by omega⟩
        (by change i.val < 15 + j.val; have := i.isLt; omega)
    have hsem_eq : rustSemOfPrefixR pubR sp hsem pc C gCol dCol reg sorted padQ
        checks (Pf (15 + j.val)) = PayloadW10.withQ r (PayloadW10.prefixQ (Pf (15 + j.val))) := by
      unfold rustSemOfPrefixR PayloadW10.withQ
      dsimp only
      rw [hh1j, hprej]
    rw [hsem_eq]
    exact (PayloadW10.round_causal r (PayloadW10.prefixQ (Pf (15 + j.val))) r.chQ j
      (hprefixQ_read (15 + j.val) (by have := j.isLt; omega) 14 (by omega))
      (fun i hi => hprefixQ_read (15 + j.val) (by have := j.isLt; omega) ⟨15 + i.val, by omega⟩
        (by change 15 + i.val < 15 + j.val; omega))).trans
      (congrArg (fun s => s.round j) (withQ_self r))
  have hclaims_eq : r.claimsFn = PointClaimsW7.claimsRust r :=
    claimsRust_eq_of_cols base0 r rfl rfl rfl rfl
  have h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) := by
    rw [hc_o, ho_eq, hclaims_eq, payloads_row25, hmH_eq]
    refine row25_eq_beforeZ0 r
      (OpeningW10.lowChallenges (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 hh.sem_rows)
      (g (c.S H data q) H c.pub (c.st data q) 25) (g (c.S H data q) H c.pub (c.st data q) 26) ?_
    intro k
    unfold SelectedOpeningFunctionals.alpha OpeningW10.lowChallenges
    simp only [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dif_pos (show 15 + k.val < 25 by omega), Option.getD_some]
    rfl
  have ht : TerminalW7.TermRun r x :=
    honestTermRun x w hw.1 pubR sp hsem hpub pc hprov hfeeCanon r rfl
  have htrace : TraceOK r x w := by
    refine ⟨hw.1.1.1, HelperColumnW8.proverPad_map IdentifyW6.lift padQ hp, ?_⟩
    by_cases hv : x.variant = .withdrawal
    · left
      have hT : T = HonestCopyHelper.traceOf x w hw.1.1.1.1 hv := by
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
      have hT : T = HonestCopyHelper.traceOfT x w hw.1.1.1 hv' := by
        show honestTrace x w hw.1 = _
        unfold honestTrace
        split
        · rename_i h; rw [hv'] at h; cases h
        · rfl
      refine ⟨hv', ?_, ?_⟩
      · intro c' b' hnm; exact (hM c' b' hnm).trans (congrFun (congrFun hT c') b')
      · rw [← hT]; exact hpole_run
  have harith : AspisR33.arithmeticSR33 p q tr = true :=
    ComposeW11.complete_w11_wallet x w hw.1 H p q tr data (batch mH g27) c hh r
      rfl h14 hcoef h25 T reg sched rfl sorted (fun _ => Iff.rfl)
      padQ hh1H rfl hp hreg hM hpole_run (honestMaskFn_def r rfl) hclaims_eq ht htrace hmatch
  have hctag : c.pub.tag = 2 := by rw [hc_pub]; exact htag
  have hdec : ∀ m, (eval H (AspisRR.RoundKS14.decision node p.wire tr m)).2 = true :=
    decision_of_holds node c x H p q tr data hh hctag hall harith
  have hhit : (eval H (AspisR33.HitMass.verifier D (AspisRR.RoundKS14.decision node)
      ⟨pub, proofOf (c.S H data q) H pub (c.st data q), p.wire⟩)).2 = true := by
    have hh0 := hitMass_verifier_of_holds node c x H p q tr data hh hctag hall harith
    rw [hc_pub, hc_D] at hh0
    exact hh0
  exact ⟨p, q, tr, data, batch mH g27, c, hc_pub, hh, hmatch, hparse, hall, harith, hdec, hhit⟩

end UniversalPub

/-- W15 universal-`pub` completeness at `AspisRR.RoundKS23.node` for arbitrary `(C, g, d, padQ, s)`. -/
theorem complete_w15_wallet_ks23_for_pub
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletHonest20 x w)
    (pub : LiteralTranscript.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (H : Bytes → State) (s : Nat → Nat → State)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (C : R0P.Trace HonestSpend.M31)
    (hM : HonestMaskReads.Agree C (honestTrace x w hw.1))
    (gCol dCol : Fin 1024 → QM31Exact)
    (padQ : Fin 1024 → QM31Exact)
    (hp : HonestHelperW2.ProverPad padQ) :
    CompleteConclusionForPub AspisRR.RoundKS23.node x w hw pub H s D C gCol dCol padQ :=
  complete_w15_wallet_node_for_pub AspisRR.RoundKS23.node H s
    x w hw pub htag hpubW D E C hM gCol dCol padQ hp

/-- W15 universal-`pub` completeness at `AspisRR.RoundKS23.node` instantiated with Rust-shaped
randomness (`rustMaskedTrace`, arbitrary `g`, `balancedD`, `samplePad`, arbitrary salts `s`). -/
theorem complete_w15_wallet_rust_random_for_pub
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletHonest20 x w)
    (pub : LiteralTranscript.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (H : Bytes → State) (s : Nat → Nat → State)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (m : Fin 29 → Fin 1024 → HonestSpend.M31)
    (gCol dRaw : Fin 1024 → QM31Exact)
    (padDraws : Fin 1024 → QM31Exact) :
    CompleteConclusionForPub AspisRR.RoundKS23.node x w hw pub H s D
      (rustMaskedTrace (honestTrace x w hw.1) m) gCol (balancedD dRaw)
      (HonestHelperW2.samplePad padDraws) :=
  complete_w15_wallet_node_for_pub AspisRR.RoundKS23.node H s
    x w hw pub htag hpubW D E (rustMaskedTrace (honestTrace x w hw.1) m)
    (agree_rustMaskedTrace (honestTrace x w hw.1) m)
    gCol (balancedD dRaw) (HonestHelperW2.samplePad padDraws)
    (HonestHelperW2.samplePad_prover padDraws)

/-- W15 universal-`pub` completeness at `AspisRR.RoundKS14.oldNode`. -/
theorem complete_w15_wallet_oldNode_for_pub
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletHonest20 x w)
    (pub : LiteralTranscript.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (H : Bytes → State) (s : Nat → Nat → State)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (C : R0P.Trace HonestSpend.M31)
    (hM : HonestMaskReads.Agree C (honestTrace x w hw.1))
    (gCol dCol : Fin 1024 → QM31Exact)
    (padQ : Fin 1024 → QM31Exact)
    (hp : HonestHelperW2.ProverPad padQ) :
    CompleteConclusionForPub AspisRR.RoundKS14.oldNode x w hw pub H s D C gCol dCol padQ :=
  complete_w15_wallet_node_for_pub AspisRR.RoundKS14.oldNode H s
    x w hw pub htag hpubW D E C hM gCol dCol padQ hp

#print axioms complete_w15_wallet_node_for_pub
#print axioms complete_w15_wallet_ks23_for_pub
#print axioms complete_w15_wallet_rust_random_for_pub
#print axioms complete_w15_wallet_oldNode_for_pub

end AspisRefine.HonestOpeningCausalW15
end
