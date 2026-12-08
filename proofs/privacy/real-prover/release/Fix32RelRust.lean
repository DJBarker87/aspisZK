import PlatformWord
import Fix31RelBound
import Fix32LiveCampaign
import Fix32RowDerivations
import PvFinalTheorem

/-!
# Fix32RelRust — Platform-Free Release Rust-Page Privacy Headlines (Slot-0 `havBelow` + Adopted `arrayMapProver`)

Supersedes `Fix31RelRust` with two Audit 32 repairs:
1. **Slot-0 `havBelow`** (MEDIUM-2): weakens `havBelow` from all 16 draw slots to slot `0` only:
   `∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0`, covering every legitimate
   per-call entropy failure at draws `1..15` (runs where draw `0` returns zero are paid inside
   the `40 * n / 2^256` `nonZeroSecretsExtra n` term).
2. **Single adopted array-map hypothesis** (HIGH-1): replaces the four separate array-map
   hypotheses (`mapId`, `mapRow`, `hmapQ`, `hmap`, two of which Audit 32 disputed) with the ONE
   owner-adopted `AspisContracts.CoreArraySliceOps.arrayMapProver` (1 December 2026,
   `OWNER-ROWS-S7.md` Row S7-1), deriving all four in `Fix32RowDerivations`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.Fix32

open scoped BigOperators
open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.T1AssemblyPivot (indicator)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall HonestCall.Rev2 V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Own3
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Join2 ManySpend.AdaptivePublic
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Final
open PTOP.R2L.FixKeys PTOP.R2L.FixStore PTOP.R2L.FixQuick PTOP.R2L.FixChain
open PTOP.R2L.Fix31 PTOP.R2L.Fix31Live PTOP.R2L.Fix31Rel
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList PvFinal

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.MsFinal.relSpecOfProto
  ManySpend.Join2.statementEnv compactProofVecOfPublication
  PTOP.R2L.FixStore.emittedQuickCampaignObsStore

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Auxiliary Conditioning Helpers -/

private theorem law_mass_push' {T Z : Type} (L : Law T) (f : T → Z) (event : Z → Prop) :
    (push L f).mass event = L.mass (fun t => event (f t)) := by
  simp only [Law.mass, push, List.map_map, Function.comp_def]

private theorem exp_const_law {T : Type} (L : Law T) (c : ℚ) :
    expectation L (fun _ => c) = c := expectation_const L c

private theorem uploadRealLaw_aux_mass {n : Nat} {Aux : Type}
    (D : Finset Bytes) (outside : Bytes → State)
    (base program : Fin n → State) (auxLaw : Law Aux) (P : Aux → Prop) :
    (uploadRealLaw D outside base program auxLaw).mass (fun x => P x.2.2) = auxLaw.mass P := by
  rw [mass_expectation, uploadRealLaw, expectation_bind]
  have h1 : ∀ seeds : Fin n → Fin 8 → Seed32,
      expectation (uploadOracleLaw D outside base program seeds) (fun H =>
        expectation (push auxLaw (fun aux => (H, uploadKeys H base program seeds, aux)))
          (fun x => indicator (P x.2.2))) = auxLaw.mass P := by
    intro seeds
    have h2 : ∀ H : Bytes → State,
        expectation (push auxLaw (fun aux => (H, uploadKeys H base program seeds, aux)))
          (fun x => indicator (P x.2.2)) = auxLaw.mass P := by
      intro H
      rw [expectation_push, ← mass_expectation]
    simp_rw [h2]
    exact exp_const_law _ _
  simp_rw [expectation_bind, h1]
  exact exp_const_law _ _

private theorem uploadIdealLaw_aux_mass {n : Nat} {Aux : Type}
    (D : Finset Bytes) (outside : Bytes → State) (auxLaw : Law Aux) (P : Aux → Prop) :
    (@uploadIdealLaw n Aux D outside auxLaw).mass (fun x => P x.2.2) = auxLaw.mass P := by
  rw [mass_expectation, uploadIdealLaw, expectation_bind]
  have h1 : ∀ table : ↥D → State,
      expectation (uniformLaw (Fin n → Fin 8 → State)) (fun K =>
        expectation (push auxLaw (fun aux => (extendTable D outside table, K, aux)))
          (fun x => indicator (P x.2.2))) = auxLaw.mass P := by
    intro table
    have h2 : ∀ K : Fin n → Fin 8 → State,
        expectation (push auxLaw (fun aux => (extendTable D outside table, K, aux)))
          (fun x => indicator (P x.2.2)) = auxLaw.mass P := by
      intro K
      rw [expectation_push, ← mass_expectation]
    simp_rw [h2]
    exact exp_const_law _ _
  simp_rw [expectation_bind, h1]
  exact exp_const_law _ _

private theorem dist_mass_agree_on_good {T : Type} (L : Law T) (P Q Good : T → Prop)
    (hagree : ∀ t, Good t → (P t ↔ Q t)) :
    distributionDistance (L.mass P) (L.mass Q) ≤ L.mass (fun t => ¬ Good t) := by
  have hle : ∀ (A B : T → Prop), (∀ t, Good t → (A t → B t)) →
      L.mass A - L.mass B ≤ L.mass (fun t => ¬ Good t) := by
    intro A B hAB
    rw [mass_expectation, mass_expectation, mass_expectation]
    have hpt : ∀ t, indicator (A t) ≤ indicator (B t) + indicator (¬ Good t) := by
      intro t
      unfold indicator
      by_cases hg : Good t
      · by_cases ha : A t
        · rw [if_pos ha, if_pos (hAB t hg ha), if_neg (not_not.mpr hg)]; norm_num
        · rw [if_neg ha, if_neg (not_not.mpr hg)]; split <;> norm_num
      · rw [if_pos hg]; split <;> split <;> norm_num
    have hsum : expectation L (fun t => indicator (A t)) ≤
        expectation L (fun t => indicator (B t)) + expectation L (fun t => indicator (¬ Good t)) := by
      unfold expectation listExpect
      have hcore : ∀ xs : List (T × ℚ), (∀ p ∈ xs, 0 ≤ p.2) →
          (xs.map fun z => z.2 * indicator (A z.1)).sum ≤
            (xs.map fun z => z.2 * indicator (B z.1)).sum +
            (xs.map fun z => z.2 * indicator (¬ Good z.1)).sum := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hnn
          simp only [List.map_cons, List.sum_cons]
          have hhd := mul_le_mul_of_nonneg_left (hpt hd.1) (hnn hd List.mem_cons_self)
          have htl := ih (fun p hp => hnn p (List.mem_cons_of_mem _ hp))
          linarith
      exact hcore L.weights L.nonnegative
    linarith
  simp only [distributionDistance, max_le_iff]
  exact ⟨hle P Q (fun t hg => (hagree t hg).mp), hle Q P (fun t hg => (hagree t hg).mpr)⟩

private theorem dist_triangle (a b c : ℚ) :
    distributionDistance a c ≤ distributionDistance a b + distributionDistance b c := by
  simp only [distributionDistance, max_le_iff]
  constructor <;> linarith [le_max_left (a - b) (b - a), le_max_right (a - b) (b - a),
    le_max_left (b - c) (c - b), le_max_right (b - c) (c - b)]

private theorem rom_upload_keys_game_hop_fresh_goodAux
    {n : Nat} {Aux α : Type}
    (B : Finset State)
    (D : Finset Bytes) (outside : Bytes → State)
    (base program : Fin n → State)
    (auxLaw : Law Aux)
    (GoodAux : Aux → Prop) (epsAux : ℚ) (hgood : auxLaw.mass (fun aux => ¬ GoodAux aux) ≤ epsAux)
    (dummy : α)
    (F_real F_ideal : (Bytes → State) → (Fin n → Fin 8 → State) → Aux → α)
    (Q : (Bytes → State) → (Fin n → Fin 8 → State) → Aux → List Bytes)
    (Q_tot : Nat)
    (hfresh_eq : ∀ H K aux, KeysFresh B K → GoodAux aux → F_real H K aux = F_ideal H K aux)
    (htrace : ∀ H₁ H₂ K aux, (∀ q ∈ Q H₁ K aux, H₁ q = H₂ q) →
      F_ideal H₁ K aux = F_ideal H₂ K aux)
    (hbudget : ∀ H K aux, (Q H K aux).length ≤ Q_tot)
    (test : α → Prop) :
    distributionDistance
      ((uploadRealLaw D outside base program auxLaw).mass (fun x => test (F_real x.1 x.2.1 x.2.2)))
      ((uploadIdealLaw D outside auxLaw).mass (fun x => test (F_ideal x.1 x.2.1 x.2.2))) ≤
      uploadFreshExtra (Q_tot : ℚ) n B.card + 2 * epsAux := by
  let F_real' := fun H K aux => if GoodAux aux then F_real H K aux else dummy
  let F_ideal' := fun H K aux => if GoodAux aux then F_ideal H K aux else dummy
  have hmid := rom_upload_keys_game_hop_fresh B D outside base program auxLaw
    F_real' F_ideal' Q Q_tot
    (by
      intro H K aux hkf
      dsimp only [F_real', F_ideal']
      split_ifs with hg
      · exact hfresh_eq H K aux hkf hg
      · rfl)
    (by
      intro H₁ H₂ K aux hagree
      dsimp only [F_ideal']
      split_ifs with hg
      · exact htrace H₁ H₂ K aux hagree
      · rfl)
    hbudget test
  have hreal_diff :
      distributionDistance
        ((uploadRealLaw D outside base program auxLaw).mass (fun x => test (F_real x.1 x.2.1 x.2.2)))
        ((uploadRealLaw D outside base program auxLaw).mass (fun x => test (F_real' x.1 x.2.1 x.2.2))) ≤
      epsAux := by
    have h1 := dist_mass_agree_on_good (uploadRealLaw D outside base program auxLaw)
      (fun x => test (F_real x.1 x.2.1 x.2.2))
      (fun x => test (F_real' x.1 x.2.1 x.2.2))
      (fun x => GoodAux x.2.2)
      (fun x hg => by simp [F_real', hg])
    rw [uploadRealLaw_aux_mass D outside base program auxLaw (fun aux => ¬ GoodAux aux)] at h1
    exact h1.trans hgood
  have hideal_diff :
      distributionDistance
        ((uploadIdealLaw D outside auxLaw).mass (fun x => test (F_ideal' x.1 x.2.1 x.2.2)))
        ((uploadIdealLaw D outside auxLaw).mass (fun x => test (F_ideal x.1 x.2.1 x.2.2))) ≤
      epsAux := by
    have h1 := dist_mass_agree_on_good (uploadIdealLaw D outside auxLaw)
      (fun x => test (F_ideal' x.1 x.2.1 x.2.2))
      (fun x => test (F_ideal x.1 x.2.1 x.2.2))
      (fun x => GoodAux x.2.2)
      (fun x hg => by simp [F_ideal', hg])
    rw [uploadIdealLaw_aux_mass (n := n) D outside auxLaw (fun aux => ¬ GoodAux aux)] at h1
    exact h1.trans hgood
  have ht1 := dist_triangle
    ((uploadRealLaw D outside base program auxLaw).mass (fun x => test (F_real x.1 x.2.1 x.2.2)))
    ((uploadRealLaw D outside base program auxLaw).mass (fun x => test (F_real' x.1 x.2.1 x.2.2)))
    ((uploadIdealLaw D outside auxLaw).mass (fun x => test (F_ideal' x.1 x.2.1 x.2.2)))
  have ht2 := dist_triangle
    ((uploadRealLaw D outside base program auxLaw).mass (fun x => test (F_real x.1 x.2.1 x.2.2)))
    ((uploadIdealLaw D outside auxLaw).mass (fun x => test (F_ideal' x.1 x.2.1 x.2.2)))
    ((uploadIdealLaw D outside auxLaw).mass (fun x => test (F_ideal x.1 x.2.1 x.2.2)))
  linarith

private theorem compiledRow_withCombinedGuard4_publicCheck_eq'
    (c1 : CompiledPayment)
    (w : ManySpend.Witness F) (x : AspisRR.Public) (hist : AspisRR.History) :
    let r := compiledRow (withCombinedGuard4 realModelNonDegenerateCheck c1)
    let P := AllPay.protocol c1.effects c1.payment c1.compiled
    (ManySpend.input Compile.maskPivot r.protocol.g r.protocol.base (protocolLayout r.protocol)
      r.protocol.words r.protocol.tower r.protocol.ext r.protocol.terminal
      r.protocol.domain r.protocol.queryPoint r.protocol.foldPoint
      realModelEarlyGuard r.protocol.traceGuard realModelGuard4
      r.aw r.ae w x hist).publicCheck =
    (ManySpend.input Compile.maskPivot P.g P.base (protocolLayout P)
      P.words P.tower P.ext P.terminal P.domain P.queryPoint P.foldPoint
      P.earlyGuard P.traceGuard realModelGuard4
      c1.effects.allocateWeights c1.effects.allocateEvaluation w x hist).publicCheck := by
  dsimp only [compiledRow, withCombinedGuard4, AllPay.protocol, AllPayModel.protocol,
    Compile.compiledSourceModel, CompileB.terminalModel, Compile.sourceInputs,
    ManySpend.input, PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
  rfl

/-! ## 2. Release Rust-Page Privacy Headline (Exact Unrounded Bound) -/

/-- **Platform-Free Release Rust-Page Privacy Headline (`PTOP.R2L.Fix32.privacy_rust_page_release`)**:
- Object: `emittedClientQuickCampaignObsStorePost`.
- Store: per-reservation `WalletStoreContractLive`.
- Randomness: slot-0 `havBelow` (`∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0`) + `havFail`.
- Array map: single adopted `harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver`
  (deriving `mapId`, `mapRow`, `hmapQ`, `hmap`).
- Bound: exact unrounded `releasePrivacyBound q k n p (seen s0).card`. -/
theorem privacy_rust_page_release
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    -- Rust stdlib & zeroize library rows (zero PlatformWord64 hypothesis)
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    -- General per-reservation wallet nonce store contract
    (S UA : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State)
    (availState : S → UA)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    -- Finite host allocation success (3 pure try_reserve_exact rows)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    -- Per-payment compilation, guards, availability & uniform OS RNG
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    -- Per-call mid-retry RNG availability schedule (slot 0 only for havBelow)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    -- Campaign parameters
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 stStore avail failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (seen s0).card := by
  have _ := anyTable_length_eq (U.map (withCombinedGuard4 realModelNonDegenerateCheck))
    (List.pairwise_map.mpr (hdistinct.imp fun h => h))
  intro U' c0' h0' schedule fallback entry rows distinct serialize side rel env pubOf f C allowedB C_mask RPq ownLaw Dbig L_upload L_ideal
  have mapRow : I3.StdArrayMapPointwise19 := stdArrayMapPointwise19_of_arrayMapProver harrayMap
  have hmap : Pin3Con.StdArrayMapTotal := stdArrayMapTotal_of_arrayMapProver harrayMap
  have hmapQ : ArrayMapQueryWords8 := arrayMapQueryWords8_of_arrayMapProver harrayMap
  have hA' : ∀ c ∈ U', ∀ t, (c.effects.data t).available = A t := by
    intro c hc t; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact hA c1 hc1 t
  have heg' : ∀ c ∈ U', c.effects.earlyGuard = realModelEarlyGuard := by
    intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact heg c1 hc1
  have htg' : ∀ c ∈ U', c.effects.traceGuard = realModelTraceGuard := by
    intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact htg c1 hc1
  have hg4' : ∀ c ∈ U', c.effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch := by
    intro c hc
    obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc
    show (fun ch => c1.effects.guard4 ch && realModelNonDegenerateCheck ch) =
      fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch
    rw [hg4 c1 hc1]
  have hreturned' : ∀ c' ∈ U', I3.CompileReturn32 c'.payment c'.compiled :=
    returned_withCombinedGuard4 U realModelNonDegenerateCheck returned
  have haw' : ∀ c' ∈ U', ∀ m k', c'.effects.allocateWeights m k' = true :=
    weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total
  have hae' : ∀ c' ∈ U', ∀ q', c'.effects.allocateEvaluation q' = true :=
    evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total
  have hallocGlue : PTOP.R2L.Glue.Stage4AllocSuccess :=
    halloc.toGlue platformWord_holds (hrev_of_revBits revBits) (contents_exact_of_tryReserve tryReserveContents)
  have hclass : ManySpend.CampOwn.Class C (q + n * pubFinishQueries) k n p :=
    compilePost_cbounded pubOf env.contextStep f pubFinishQueries C' () q k n p hclass'
  have hclass_mask : ManySpend.CampOwn.Class C_mask (q + n * pubFinishQueries) k n p :=
    maskCampaign_cbounded allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
      (q + n * pubFinishQueries) k n p hclass
  let baseRP := providerWithAG attAdapter rows fallback entry side rel blankStore blankStore A
    realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    cost charges serialize exposed
  let RPq' := { baseRP with
    base := { baseRP.base with
      code := fun i c r x w pc st seed =>
        let j := Multi.lookup rows fallback x
        let row := rows j
        let P := row.protocol
        quickNativeCodeAllSlots Compile.maskPivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.traceGuard realModelGuard4 realModelNonDegenerateCheck P.domain
          row.aw row.ae serialize i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } }
  have htg_rows : ∀ j : Fin schedule.length, (rows j).protocol.traceGuard = realModelTraceGuard :=
    anyTraceGuard_const U' realModelTraceGuard htg'
  have hRPq_eq : RPq = RPq' := rfl
  have hSuf : ∀ (i : Fin schedule.length) (w : ManySpend.Witness F) (x : AspisRR.Public)
      (hist : AspisRR.History) (ch : PublicChallenges7),
      (rows i).protocol.traceGuard ch = true →
      realModelGuard4 ch = true →
      realModelNonDegenerateCheck ch = true →
      (ManySpend.input Compile.maskPivot (rows i).protocol.g (rows i).protocol.base
        (protocolLayout (rows i).protocol) (rows i).protocol.words (rows i).protocol.tower
        (rows i).protocol.ext (rows i).protocol.terminal (rows i).protocol.domain
        (rows i).protocol.queryPoint (rows i).protocol.foldPoint
        realModelEarlyGuard (rows i).protocol.traceGuard realModelGuard4
        (rows i).aw (rows i).ae w x hist).publicCheck ch = true := by
    intro i w x hist ch htc hgc hndc
    obtain ⟨c1, hc1, hcj⟩ := List.mem_map.mp (anyTable_mem U' i)
    have htg_i : (rows i).protocol.traceGuard = realModelTraceGuard := by
      show schedule[i].effects.traceGuard = realModelTraceGuard
      rw [← hcj]; exact htg c1 hc1
    rw [htg_i] at htc
    have hs := quickSufficient_real_uncond U c1 hc1 w x hist ch htc hgc hndc
    have hEqP : (ManySpend.input Compile.maskPivot (rows i).protocol.g (rows i).protocol.base
        (protocolLayout (rows i).protocol) (rows i).protocol.words (rows i).protocol.tower
        (rows i).protocol.ext (rows i).protocol.terminal (rows i).protocol.domain
        (rows i).protocol.queryPoint (rows i).protocol.foldPoint
        realModelEarlyGuard (rows i).protocol.traceGuard realModelGuard4
        (rows i).aw (rows i).ae w x hist).publicCheck =
      (ManySpend.input Compile.maskPivot (AllPay.protocol c1.effects c1.payment c1.compiled).g
        (AllPay.protocol c1.effects c1.payment c1.compiled).base
        (protocolLayout (AllPay.protocol c1.effects c1.payment c1.compiled))
        (AllPay.protocol c1.effects c1.payment c1.compiled).words
        (AllPay.protocol c1.effects c1.payment c1.compiled).tower
        (AllPay.protocol c1.effects c1.payment c1.compiled).ext
        (AllPay.protocol c1.effects c1.payment c1.compiled).terminal
        (AllPay.protocol c1.effects c1.payment c1.compiled).domain
        (AllPay.protocol c1.effects c1.payment c1.compiled).queryPoint
        (AllPay.protocol c1.effects c1.payment c1.compiled).foldPoint
        (AllPay.protocol c1.effects c1.payment c1.compiled).earlyGuard
        (AllPay.protocol c1.effects c1.payment c1.compiled).traceGuard realModelGuard4
        c1.effects.allocateWeights c1.effects.allocateEvaluation w x hist).publicCheck := by
      change (ManySpend.input Compile.maskPivot (compiledRow schedule[i]).protocol.g
        (compiledRow schedule[i]).protocol.base (protocolLayout (compiledRow schedule[i]).protocol)
        (compiledRow schedule[i]).protocol.words (compiledRow schedule[i]).protocol.tower
        (compiledRow schedule[i]).protocol.ext (compiledRow schedule[i]).protocol.terminal
        (compiledRow schedule[i]).protocol.domain (compiledRow schedule[i]).protocol.queryPoint
        (compiledRow schedule[i]).protocol.foldPoint realModelEarlyGuard
        (compiledRow schedule[i]).protocol.traceGuard realModelGuard4
        (compiledRow schedule[i]).aw (compiledRow schedule[i]).ae w x hist).publicCheck = _
      rw [← hcj]
      exact compiledRow_withCombinedGuard4_publicCheck_eq' c1 w x hist
    rw [hEqP]
    exact hs
  let mkDraw : (Bytes → State) → (Fin n → Fin 8 → State) →
      ((Fin p → PC50) × (Fin n → Multi.TableSeed (WireMulti.protocols rows))) →
      Draw Unit Bytes State (WireMulti.Seed rows) :=
    fun H K aux => drawWithUpload (WireMulti.protocols rows) H K aux.2
      (Own3.restOf (WireMulti.protocols rows) outside tailSeed aux.1)
  let realObsPost : Draw Unit Bytes State (WireMulti.Seed rows) →
      Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) :=
    fun d => emittedClientQuickCampaignObsStorePost U' fallback entry rel
      s0 stStore avail failure true platformWord_holds env C' d
  let idealRealObsPost : Draw Unit Bytes State (WireMulti.Seed rows) →
      Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) :=
    fun d => projectObs pubOf f pubFinishQueries ()
      (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
        (pobservation (pexecution RPq env .real () C_mask d)))
  let simObsPost : Draw Unit Bytes State (WireMulti.Seed rows) →
      Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) :=
    fun d => projectObs pubOf f pubFinishQueries ()
      (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
        (pobservation (pexecution RPq env .simulated () C_mask d)))
  let F_real := fun H K aux => realObsPost (mkDraw H K aux)
  let F_ideal := fun H K aux => idealRealObsPost (mkDraw H K aux)
  let Q := fun H K aux =>
    logReads (HonestCall.execution RPq.base env .real () C_mask (mkDraw H K aux)).2
  have hfresh_eq : ∀ H K aux, KeysFresh (insert zeroState (seen s0)) K →
      NonZeroTape0Aux n p aux → F_real H K aux = F_ideal H K aux := by
    intro H K aux hkf hnzAux
    dsimp only [F_real, F_ideal, realObsPost, idealRealObsPost]
    have hproj := emittedClientQuickCampaignObsStorePost_eq_projectObs U' fallback entry rel
      s0 stStore avail failure true platformWord_holds env C' (mkDraw H K aux)
    obtain ⟨hcf, hnzDraw⟩ := keysFresh_and_aux_imp_batchNonZero (WireMulti.protocols rows)
      (seen s0) H K aux outside tailSeed hkf hnzAux
    have hcamp := PTOP.R2L.Fix32.emittedQuickCampaignObsStore_eq_maskObs_of_fresh_nonzero
      U' fallback entry side rel A hA' realModelTraceGuard
      cost charges exposed s0 stStore seen availState ioOk ioNext wc
      rngCap avail havBelow havFail failure true
      platformWord_holds mapRow (contents_exact_of_tryReserve tryReserveContents)
      reserve72 hco htz hrange hpair
      sortTotal sortAdopted dedupTotal dedupAdopted
      intoIter mt1 mt2 mt3 zRow (hrev_of_revBits revBits) htry_arr
      hmap hclone hopt64 hunwrap
      (mkGuardLibraryRows2 platformWord_holds tryReserveContents hmap sortAdopted dedupAdopted optBranch revBits)
      hmapQ (hRevSpec_of_revBits revBits)
      wrap32 wrap64 row32 row64 hasref32
      hAlloc57 hallocGlue havail8 hreturned' htg' haw' hae'
      env (q + n * pubFinishQueries) k n p C hclass (mkDraw H K aux) hcf hnzDraw
    exact hproj.trans (congrArg (projectObs pubOf f pubFinishQueries ()) hcamp)
  have htrace : ∀ H₁ H₂ K aux, (∀ q' ∈ Q H₁ K aux, H₁ q' = H₂ q') →
      F_ideal H₁ K aux = F_ideal H₂ K aux := by
    intro H₁ H₂ K aux hagree
    dsimp only [F_ideal, idealRealObsPost]
    have hdraw_eq : mkDraw H₂ K aux = { mkDraw H₁ K aux with oracle := H₂ } := rfl
    rw [hdraw_eq]
    exact congrArg (fun obs => projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0) obs))
      (pexecution_real_congr_oracle RPq env () C_mask (mkDraw H₁ K aux) H₂ hagree)
  have hbudget : ∀ H K aux, (Q H K aux).length ≤ ManySpend.CampOwn.phase (q + n * pubFinishQueries) k n p := by
    intro H K aux
    have hq_eq := quickProviderAllSlots_real_reads_le_phase rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
      env
      (statementEnv_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
        ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
      (statementEnv_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
        ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
      (q + n * pubFinishQueries) k n p C_mask hclass_mask (mkDraw H K aux)
    have hEqRP : RPq = { providerWithAG attAdapter rows fallback entry side rel blankStore blankStore A
        realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
        cost charges serialize exposed with
      base := { (providerWithAG attAdapter rows fallback entry side rel blankStore blankStore A
        realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
        cost charges serialize exposed).base with
        code := fun i c r x w pc st seed =>
          let j := Multi.lookup rows fallback x
          let row := rows j
          let P := row.protocol
          quickNativeCodeAllSlots Compile.maskPivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck P.domain
            row.aw row.ae serialize i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } } := by
      dsimp only [RPq, ManySpend.Quick.AllSlots.quickProviderAllSlots]
      congr 1; congr 1
      funext i c r x w pc st seed
      rw [htg_rows (Multi.lookup rows fallback x)]
    change (logReads (HonestCall.execution RPq.base env .real () C_mask (mkDraw H K aux)).2).length ≤ _
    rw [hEqRP]
    exact hq_eq
  have hL_upload :
      L_upload.mass (fun d => test (realObsPost d)) =
      (uploadRealLaw Dbig outside base program (randAuxLaw (WireMulti.protocols rows) n p ownLaw)).mass
        (fun x => test (F_real x.1 x.2.1 x.2.2)) :=
    law_mass_push' _ _ _
  have hL_ideal :
      L_ideal.mass (fun d => test (idealRealObsPost d)) =
      (uploadIdealLaw Dbig outside (randAuxLaw (WireMulti.protocols rows) n p ownLaw)).mass
        (fun x => test (F_ideal x.1 x.2.1 x.2.2)) := by
    exact (uploadIdealLaw_eq_randLaw (WireMulti.protocols rows) Dbig n p outside tailSeed ownLaw
      (fun d => test (idealRealObsPost d))).symm
  have hhop1_raw :
      distributionDistance
        (L_upload.mass (fun d => test (realObsPost d)))
        (L_ideal.mass (fun d => test (idealRealObsPost d))) ≤
      uploadFreshExtra (ManySpend.CampOwn.phase (q + n * pubFinishQueries) k n p : ℚ) n
        (insert zeroState (seen s0)).card + 2 * (16 * (n : ℚ) / (2 : ℚ) ^ 256) := by
    rw [hL_upload, hL_ideal]
    exact rom_upload_keys_game_hop_fresh_goodAux (insert zeroState (seen s0)) Dbig outside base program
      (randAuxLaw (WireMulti.protocols rows) n p ownLaw)
      (NonZeroTape0Aux n p) (16 * (n : ℚ) / (2 : ℚ) ^ 256)
      (randAuxLaw_not_nonZeroTape0Aux_le (WireMulti.protocols rows) n p ownLaw)
      (false, []) F_real F_ideal Q
      (ManySpend.CampOwn.phase (q + n * pubFinishQueries) k n p)
      hfresh_eq htrace hbudget test
  have hcard_ins : (insert zeroState (seen s0)).card ≤ (seen s0).card + 1 := Finset.card_insert_le _ _
  have hhop1 :
      distributionDistance
        (L_upload.mass (fun d => test (realObsPost d)))
        (L_ideal.mass (fun d => test (idealRealObsPost d))) ≤
      uploadFreshExtra (ManySpend.CampOwn.phase (q + n * pubFinishQueries) k n p : ℚ) n (seen s0).card +
        nonZeroSecretsExtra n := by
    have huf : uploadFreshExtra (ManySpend.CampOwn.phase (q + n * pubFinishQueries) k n p : ℚ) n
          (insert zeroState (seen s0)).card ≤
        uploadFreshExtra (ManySpend.CampOwn.phase (q + n * pubFinishQueries) k n p : ℚ) n (seen s0).card +
          8 * (n : ℚ) / (2 : ℚ) ^ 256 := by
      unfold uploadFreshExtra
      have hcQ : ((insert zeroState (seen s0)).card : ℚ) ≤ ((seen s0).card : ℚ) + 1 := by
        exact_mod_cast hcard_ins
      have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      push_cast
      nlinarith
    unfold nonZeroSecretsExtra
    linarith
  let testWire : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop :=
    fun obs => test (projectObs pubOf f pubFinishQueries ()
      (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0) obs))
  have hhop2_raw := privacy_many_payments_quick_real_allSlots_core_unrounded rows fallback entry distinct side rel
    blankStore A
    (anyReady_const U' A hA')
    (anyEarlyGuard_const U' realModelEarlyGuard heg')
    (anyTraceGuard_const U' realModelTraceGuard htg')
    (anyGuard4_const U' (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) hg4')
    hSuf cost charges serialize exposed env
    (statementEnv_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    (statementEnv_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    (q + n * pubFinishQueries) k n p outside tailSeed C_mask hclass_mask ownLaw testWire
  have hhop2 :
      distributionDistance
        (L_ideal.mass (fun d => test (idealRealObsPost d)))
        (L_ideal.mass (fun d => test (simObsPost d))) ≤
      unroundedAllSlotsBound (q + n * pubFinishQueries) k n p 0 := by
    have hEqR : (fun d => test (idealRealObsPost d)) =
        (fun d => testWire (pobservation (pexecution RPq' env .real () C_mask d))) := by
      funext d; dsimp only [idealRealObsPost, testWire]; rw [hRPq_eq]
    have hEqS : (fun d => test (simObsPost d)) =
        (fun d => testWire (pobservation (pexecution RPq' env .simulated () C_mask d))) := by
      funext d; dsimp only [simObsPost, testWire]; rw [hRPq_eq]
    rw [hEqR, hEqS]
    exact hhop2_raw
  have htri := dist_triangle
    (L_upload.mass (fun d => test (realObsPost d)))
    (L_ideal.mass (fun d => test (idealRealObsPost d)))
    (L_ideal.mass (fun d => test (simObsPost d)))
  change distributionDistance
    (L_upload.mass (fun d => test (realObsPost d)))
    (L_ideal.mass (fun d => test (simObsPost d))) ≤
    releasePrivacyBound q k n p (seen s0).card
  unfold releasePrivacyBound pagePrivacyBound PvFinal.pvFinalUnroundedBound
  linarith

/-! ## 3. Rounded & `q = 2^100` Evaluated Corollaries (Rust Page) -/

theorem privacy_rust_page_release_rounded
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (S UA : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (availState : S → UA)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 stStore avail failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 :=
  le_trans
    (privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits
      tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
      hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA heg htg hg4 hmu hnu rngCap avail havBelow havFail failure
      ownWallet ownEffects cost charges exposed D q k n p outside tailSeed base program C' hclass' test)
    (releasePrivacyBound_le_rounded q k n p (seen s0).card hn1 hn hseen0)

theorem privacy_rust_page_release_q100_n1
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (S UA : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (availState : S → UA)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin 1 → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' (2 ^ 100) 0 1 0)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) 0
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env 1 0 outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig 1 0 outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env 1 0 outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 stStore avail failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      1001 / (1000 * 2 ^ 59) :=
  le_trans
    (privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits
      tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
      hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA heg htg hg4 hmu hnu rngCap avail havBelow havFail failure
      ownWallet ownEffects cost charges exposed D (2 ^ 100) 0 1 0 outside tailSeed base program C' hclass' test)
    (le_of_lt (releasePrivacyBound_q100_n1 (seen s0).card hseen0).2.1)

theorem privacy_rust_page_release_q100_n20
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (S UA : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (availState : S → UA)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin (2 ^ 20) → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' (2 ^ 100) 0 (2 ^ 20) 0)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) 0
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env (2 ^ 20) 0 outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig (2 ^ 20) 0 outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env (2 ^ 20) 0 outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 stStore avail failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      103 / (100 * 2 ^ 39) :=
  le_trans
    (privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits
      tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
      hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA heg htg hg4 hmu hnu rngCap avail havBelow havFail failure
      ownWallet ownEffects cost charges exposed D (2 ^ 100) 0 (2 ^ 20) 0 outside tailSeed base program C' hclass' test)
    (le_of_lt (releasePrivacyBound_q100_n20 (seen s0).card hseen0).2.1)

/-! ## 4. Store Instances (Rust Page): JS OPFS Journal & In-Memory Store -/

theorem privacy_rust_page_release_jsOpfs
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (s0 : JsOpfsState)
    (appendOk partialRecord : Nat → Bool) (stopOnError : Bool)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A)
      (jsOpfsIoOk appendOk) (jsOpfsIoNext appendOk stopOnError) C 0 (jsOpfsAvailState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 (jsOpfsJournalStore appendOk partialRecord stopOnError) avail failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) (jsOpfsIoOk appendOk) (jsOpfsIoNext appendOk stopOnError)
          C 0 (jsOpfsAvailState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (jsOpfsSeen s0).card :=
  privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
    hrange hpair sortAdopted dedupAdopted optBranch revBits
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    JsOpfsState (Nat × Bool) s0
    (jsOpfsJournalStore appendOk partialRecord stopOnError)
    jsOpfsSeen jsOpfsAvailState (jsOpfsIoOk appendOk) (jsOpfsIoNext appendOk stopOnError)
    (jsOpfsJournalStore_contractLive appendOk partialRecord stopOnError)
    hAlloc57 halloc havail8 weights_total evaluation_total returned A hA heg htg hg4 hmu hnu
    rngCap avail havBelow havFail failure ownWallet ownEffects cost charges exposed D q k n p
    outside tailSeed base program C' hclass' test

theorem privacy_rust_page_release_inMemoryStore
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (s0 : Store)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) (fun _ : Unit => true) (fun _ : Unit => ()) C 0 ()
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 inMemoryPairKeyStore avail failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) (fun _ : Unit => true) (fun _ : Unit => ()) C 0 ()
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (pairStoreSeen s0).card :=
  privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
    hrange hpair sortAdopted dedupAdopted optBranch revBits
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    Store Unit s0 inMemoryPairKeyStore pairStoreSeen (fun _ => ()) (fun _ => true) (fun _ => ())
    inMemoryPairKeyStore_contractLive
    hAlloc57 halloc havail8 weights_total evaluation_total returned A hA heg htg hg4 hmu hnu
    rngCap avail havBelow havFail failure ownWallet ownEffects cost charges exposed D q k n p
    outside tailSeed base program C' hclass' test

end PTOP.R2L.Fix32
end
