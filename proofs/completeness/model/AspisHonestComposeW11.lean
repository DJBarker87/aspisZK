import AspisHonestTransitionW11

/-! W11 composition of the corrected wallet domain `WalletW11.WalletHonest` with:
1. All four `TerminalW10.PublicChecks p` guards (discharging `feeBound`, `fee`, and
   `transition` from `WalletHonest`, `SourceTransitionProvenance`, and `CanonicalFee`,
   retaining only the explicit source withdrawal-amount guard);
2. Restated conditional arithmetic completeness `complete_w11_wallet` on `WalletW11.WalletHonest`.
This is a domain modelling fix (adding `NonCarry x`), not a weakening of the security target. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.ComposeW11
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5 HonestRunW5
open AspisRefine.IdentifyW6 AspisRefine.ComposeW8
open AspisR1.R3SemanticRemainingJoins
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4

/-- Derives all four `TerminalW10.PublicChecks p` guards from `WalletW11.WalletHonest x w`,
source transition provenance, canonical fee payout, and the source withdrawal-amount guard. -/
theorem publicChecks_of_wallet
    (p : SemanticPublic) (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w)
    (hpub : SpendDataMap.mapPublic Semantic.maskEmbed (Semantic.semanticPublic p) =
      AspisRefine.WideW1X.pubE x)
    (pc : TerminalW7.PubCanon p)
    (hprov : TransitionW11.SourceTransitionProvenance p)
    (hfeeCanon : Semantic.CanonicalFee p.fee_amount p.fee_payout_token_account)
    (hamt : invalid_withdrawal_amount p.withdrawal_amount = .ok false) :
    TerminalW10.PublicChecks p := by
  have hfeeEq : p.fee_amount.val = x.fee_amount.val := by
    have := congrArg (fun q => (R0P.Public.fee_amount q).val) hpub
    exact this
  have hfeeBound : p.fee_amount.val < 2 ^ 30 := by
    rw [hfeeEq]
    exact PublicW10.wallet_fee_bound x w hw.1
  exact {
    amount := hamt
    feeBound := hfeeBound
    fee := Semantic.validate_fee_of_canonical p.fee_amount p.fee_payout_token_account hfeeCanon hfeeBound
    transition := TransitionW11.validate_transition_ok_of_nonCarry p x hpub pc hprov hw.2
  }

/-- Restated conditional arithmetic completeness on the corrected wallet domain `WalletW11.WalletHonest`.
No premise of `ComposeW9.complete_w9` is silently dropped; the domain is corrected by `NonCarry x`. -/
theorem complete_w11_wallet (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w) (H : Bytes → State)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW)
    (c : Choices) (h : Holds c x H p q tr data) (r : RustSem)
    (hchQ : r.chQ = chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows)
    (h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) = IdentifyW6.lift r.maskSum)
    (hcoef : ∀ j k, (SemanticPayloadView.coeffAt (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val))
    (h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)))
    (T : R0P.Trace HonestSpend.M31) (reg : List (HelperColumnW8.RLink QM31Exact))
    (sched : List (Fin 2 → Fin 1024)) (hsched : reg.map HelperColumnW8.RLink.row = sched)
    (sorted : List (Fin 1024)) (hsorted : ∀ b, b ∈ sorted ↔ b ∈ ActiveW10.schedRows sched) (padQ : Fin 1024 → QM31Exact)
    (hrun : (HelperColumnW8.helperRust (r.pre 0) (r.pre 1) reg).bind
      (HelperColumnW8.applyPad (fun b => ActiveW10.activeRows sorted b = true) padQ) = some r.h1)
    (hpadE : r.pad = fun b => IdentifyW6.lift (padQ b))
    (hp : HonestHelperW2.ProverPad padQ)
    (hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg)
    (hM : HonestMaskReads.Agree r.C T)
    (hpole : HonestCopyHelper.OffPole (r.pre 0) (r.pre 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T))
    (hmask : MaskRefinesW8.MaskDef r) (hc : r.claimsFn = PointClaimsW7.claimsRust r)
    (t : TerminalW7.TermRun r x) (htrace : TraceOK r x w)
    (hmatch : MatchW9.MatchW9 data q q0) :
    AspisR33.arithmeticSR33 p q tr = true :=
  ComposeW9.complete_w9 x w hw.1 H p q tr data q0 c h r hchQ h14 hcoef h25
    T reg sched hsched sorted hsorted padQ hrun hpadE hp hreg hM hpole hmask hc t htrace hmatch

theorem complete_w11_wallet_total (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w) (H : Bytes → State)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW)
    (c : Choices) (h : Holds c x H p q tr data) (r : RustSem)
    (hchQ : r.chQ = chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows)
    (h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) = IdentifyW6.lift r.maskSum)
    (hcoef : ∀ j k, (SemanticPayloadView.coeffAt (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val))
    (h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)))
    (T : R0P.Trace HonestSpend.M31) (reg : List (HelperColumnW8.RLink QM31Exact))
    (sched : List (Fin 2 → Fin 1024)) (hsched : reg.map HelperColumnW8.RLink.row = sched)
    (sorted : List (Fin 1024)) (hsorted : ∀ b, b ∈ sorted ↔ b ∈ ActiveW10.schedRows sched) (padQ : Fin 1024 → QM31Exact)
    (hrun : (HelperColumnW8.helperRust (r.pre 0) (r.pre 1) reg).bind
      (HelperColumnW8.applyPad (fun b => ActiveW10.activeRows sorted b = true) padQ) = some r.h1)
    (hpadE : r.pad = fun b => IdentifyW6.lift (padQ b))
    (hp : HonestHelperW2.ProverPad padQ)
    (hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg)
    (hM : HonestMaskReads.Agree r.C T)
    (hmask : MaskRefinesW8.MaskDef r) (hc : r.claimsFn = PointClaimsW7.claimsRust r)
    (t : TerminalW7.TermRun r x) (htrace : TraceOKTotal r x w)
    (hmatch : MatchW9.MatchW9 data q q0) :
    AspisR33.arithmeticSR33 p q tr = true :=
  ComposeW9.complete_w9_total x w hw.1 H p q tr data q0 c h r hchQ h14 hcoef h25
    T reg sched hsched sorted hsorted padQ hrun hpadE hp hreg hM hmask hc t htrace hmatch

#print axioms publicChecks_of_wallet
#print axioms complete_w11_wallet
#print axioms complete_w11_wallet_total
end AspisRefine.ComposeW11
