import WrapDRel
import Rel2RelRust

/-!
# Rel2RelBrowser — Final Browser-Page Privacy Headlines Directly Over Emitted `WrapD`

Combines:
1. The unmodified emitted wallet wrapper `WrapD.spend.browser_prover.prove_payment_for_publication_with_digest`
   at the oracle digest provider (`PTOP.R2L.WrapD.emittedWrapDCampaignObs`, ZERO wrapper hypotheses via
   `PTOP.R2L.WrapD.emittedWrapDCampaignObs_eq_rust_page_release`),
2. The slim `RealCompiledPayment` / `schedAvail` / one-clause `ZeroizingArray32ZeroizeRow` base
   (`Rel2RelRust`),
3. Unconditional `Aeneas.Std` discharges of `intoIter : StdVecIntoIterU16` and
   `htry_arr : StdTryFromSliceArrayRow` (no longer binders),
4. The shipped page's fixed-size OPFS nonce-file store (`pageNonceFileStore`, `K = 65,536` in
   production, generic in `K : Nat`) and its browser in-memory fallback (`inMemoryPairKeyStore`).

Headline explicit `Prop` hypothesis count: **43**
(`19` Class A + `12` Class A7 + `6` allocation-success + `5` store/per-payment + `1` campaign budget;
`0` Class B unapproved library rows; `0` `PlatformWord64`; `0` atomic/progress-sink rows).

Imports ONLY `WrapDRel` and `Rel2RelRust` (ZERO `WrapAspis` in the transitive import closure).
Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.Rel2

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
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
open PTOP.R2L.Fix31 PTOP.R2L.Fix31Live PTOP.R2L.Fix31Rel PTOP.R2L.Fix32
open PTOP.R2L.WrapD
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList PvFinal

private abbrev Wire := ManySpend.AttSampler.Wire

private theorem dist_mass_congr_le_rel2 {α : Type} (L : Law α) (f g : α → Prop) (r b : ℚ)
    (hfg : ∀ d, f d = g d)
    (hle : distributionDistance (L.mass g) r ≤ b) :
    distributionDistance (L.mass f) r ≤ b := by
  have heq : f = g := funext hfg
  rw [heq]
  exact hle

/-! ## 1. Final Browser-Page Privacy Headline (Exact Unrounded Bound, 43 Explicit `Prop` Hypotheses) -/

theorem privacy_browser_page_release
    (U : List RealCompiledPayment) (c0 : RealCompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a.toCompiledPayment ≠ anyPub b.toCompiledPayment))
    -- Rust stdlib & zeroize library rows (19 Class A + 12 Class A7 = 31 rows;
    -- intoIter and htry_arr discharged from Aeneas.Std; zero atomic/sink/PlatformWord64)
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
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zZeroize : ZeroizingArray32ZeroizeRow)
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
    -- Finite host allocation success (3 pure try_reserve_exact rows; plus reserve72, weights_total, evaluation_total = 6)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    -- Per-payment compilation, model allocation callbacks & shared availability
    (weights_total : ∀ r ∈ U, ∀ material key, r.allocateWeights material key = true)
    (evaluation_total : ∀ r ∈ U, ∀ query, r.allocateEvaluation query = true)
    (returned : ∀ r ∈ U, I3.CompileReturn32 r.payment r.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ r ∈ U, ∀ t, (r.data t).available = A t)
    -- Per-call mid-retry RNG availability schedule (determined by A, rngCap, free availTail)
    (rngCap : Nat → Nat)
    (availTail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    -- Campaign parameters
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((U.map RealCompiledPayment.toCompiledPayment).map
        (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U_cp := U.map RealCompiledPayment.toCompiledPayment
    let c0_cp := c0.toCompiledPayment
    let h0_cp : c0_cp ∈ U_cp := List.mem_map_of_mem h0
    let U' := U_cp.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0_cp
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0_cp
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_returned U returned) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_weights_total U weights_total) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_evaluation_total U evaluation_total) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (realCompiledPayment_hmu U) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (realCompiledPayment_hnu U) _ (anyTable_mem U' i))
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
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 stStore (schedAvail A rngCap availTail) failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (seen s0).card :=
  dist_mass_congr_le_rel2 _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
      sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
      hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA rngCap availTail failure ownWallet ownEffects cost charges
      exposed D q k n p outside tailSeed base program C' hclass' test)

/-! ## 2. Rounded & `q = 2^100` Evaluated Corollaries (Browser Page) -/

theorem privacy_browser_page_release_rounded
    (U : List RealCompiledPayment) (c0 : RealCompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a.toCompiledPayment ≠ anyPub b.toCompiledPayment))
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
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zZeroize : ZeroizingArray32ZeroizeRow)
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
    (weights_total : ∀ r ∈ U, ∀ material key, r.allocateWeights material key = true)
    (evaluation_total : ∀ r ∈ U, ∀ query, r.allocateEvaluation query = true)
    (returned : ∀ r ∈ U, I3.CompileReturn32 r.payment r.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ r ∈ U, ∀ t, (r.data t).available = A t)
    (rngCap : Nat → Nat)
    (availTail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((U.map RealCompiledPayment.toCompiledPayment).map
        (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U_cp := U.map RealCompiledPayment.toCompiledPayment
    let c0_cp := c0.toCompiledPayment
    let h0_cp : c0_cp ∈ U_cp := List.mem_map_of_mem h0
    let U' := U_cp.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0_cp
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0_cp
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_returned U returned) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_weights_total U weights_total) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_evaluation_total U evaluation_total) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (realCompiledPayment_hmu U) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (realCompiledPayment_hnu U) _ (anyTable_mem U' i))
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
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 stStore (schedAvail A rngCap availTail) failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 :=
  dist_mass_congr_le_rel2 _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (privacy_rust_page_release_rounded U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
      sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
      hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hseen0 hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA rngCap availTail failure ownWallet ownEffects cost charges
      exposed D q k n p hn1 hn outside tailSeed base program C' hclass' test)

theorem privacy_browser_page_release_q100_n1
    (U : List RealCompiledPayment) (c0 : RealCompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a.toCompiledPayment ≠ anyPub b.toCompiledPayment))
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
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zZeroize : ZeroizingArray32ZeroizeRow)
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
    (weights_total : ∀ r ∈ U, ∀ material key, r.allocateWeights material key = true)
    (evaluation_total : ∀ r ∈ U, ∀ query, r.allocateEvaluation query = true)
    (returned : ∀ r ∈ U, I3.CompileReturn32 r.payment r.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ r ∈ U, ∀ t, (r.data t).available = A t)
    (rngCap : Nat → Nat)
    (availTail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((U.map RealCompiledPayment.toCompiledPayment).map
        (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin 1 → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' (2 ^ 100) 0 1 0)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U_cp := U.map RealCompiledPayment.toCompiledPayment
    let c0_cp := c0.toCompiledPayment
    let h0_cp : c0_cp ∈ U_cp := List.mem_map_of_mem h0
    let U' := U_cp.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0_cp
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0_cp
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_returned U returned) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_weights_total U weights_total) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_evaluation_total U evaluation_total) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (realCompiledPayment_hmu U) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (realCompiledPayment_hnu U) _ (anyTable_mem U' i))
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
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 stStore (schedAvail A rngCap availTail) failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      1001 / (1000 * 2 ^ 59) :=
  dist_mass_congr_le_rel2 _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (privacy_rust_page_release_q100_n1 U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
      sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
      hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hseen0 hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA rngCap availTail failure ownWallet ownEffects cost charges
      exposed D outside tailSeed base program C' hclass' test)

theorem privacy_browser_page_release_q100_n20
    (U : List RealCompiledPayment) (c0 : RealCompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a.toCompiledPayment ≠ anyPub b.toCompiledPayment))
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
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zZeroize : ZeroizingArray32ZeroizeRow)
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
    (weights_total : ∀ r ∈ U, ∀ material key, r.allocateWeights material key = true)
    (evaluation_total : ∀ r ∈ U, ∀ query, r.allocateEvaluation query = true)
    (returned : ∀ r ∈ U, I3.CompileReturn32 r.payment r.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ r ∈ U, ∀ t, (r.data t).available = A t)
    (rngCap : Nat → Nat)
    (availTail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((U.map RealCompiledPayment.toCompiledPayment).map
        (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin (2 ^ 20) → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' (2 ^ 100) 0 (2 ^ 20) 0)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U_cp := U.map RealCompiledPayment.toCompiledPayment
    let c0_cp := c0.toCompiledPayment
    let h0_cp : c0_cp ∈ U_cp := List.mem_map_of_mem h0
    let U' := U_cp.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0_cp
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0_cp
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_returned U returned) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_weights_total U weights_total) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_evaluation_total U evaluation_total) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (realCompiledPayment_hmu U) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (realCompiledPayment_hnu U) _ (anyTable_mem U' i))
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
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 stStore (schedAvail A rngCap availTail) failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      103 / (100 * 2 ^ 39) :=
  dist_mass_congr_le_rel2 _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (privacy_rust_page_release_q100_n20 U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
      sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
      hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hseen0 hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA rngCap availTail failure ownWallet ownEffects cost charges
      exposed D outside tailSeed base program C' hclass' test)

/-! ## 3. Store Instances (Browser Page): Shipped OPFS Nonce File & In-Memory Fallback -/

/-- **Shipped Browser-Page Store Instance (`nonces.bin`, fixed capacity `K`, shipped `K = 65,536`)**:
discharges `wc` unconditionally via `pageNonceFileStore_contractLive` (42 explicit `Prop` hypotheses). -/
theorem privacy_browser_page_release_nonceFile
    (U : List RealCompiledPayment) (c0 : RealCompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a.toCompiledPayment ≠ anyPub b.toCompiledPayment))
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
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zZeroize : ZeroizingArray32ZeroizeRow)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (K : Nat) (s0 : PageNonceFileState) (writeFlushOk recordHitDisk : Nat → Bool)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ r ∈ U, ∀ material key, r.allocateWeights material key = true)
    (evaluation_total : ∀ r ∈ U, ∀ query, r.allocateEvaluation query = true)
    (returned : ∀ r ∈ U, I3.CompileReturn32 r.payment r.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ r ∈ U, ∀ t, (r.data t).available = A t)
    (rngCap : Nat → Nat)
    (availTail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((U.map RealCompiledPayment.toCompiledPayment).map
        (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U_cp := U.map RealCompiledPayment.toCompiledPayment
    let c0_cp := c0.toCompiledPayment
    let h0_cp : c0_cp ∈ U_cp := List.mem_map_of_mem h0
    let U' := U_cp.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0_cp
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0_cp
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_returned U returned) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_weights_total U weights_total) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_evaluation_total U evaluation_total) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (realCompiledPayment_hmu U) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (realCompiledPayment_hnu U) _ (anyTable_mem U' i))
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
      (pageNonceFileIoOk K writeFlushOk) (pageNonceFileIoNext K) C 0 (pageNonceFileAvailState s0)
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
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 (pageNonceFileStore K writeFlushOk recordHitDisk)
        (schedAvail A rngCap availTail) failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A)
          (pageNonceFileIoOk K writeFlushOk) (pageNonceFileIoNext K) C 0 (pageNonceFileAvailState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (pageNonceFileSeen s0).card :=
  dist_mass_congr_le_rel2 _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (privacy_rust_page_release_nonceFile U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
      sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
      hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
      K s0 writeFlushOk recordHitDisk
      hAlloc57 halloc havail8 weights_total evaluation_total returned A hA rngCap availTail failure
      ownWallet ownEffects cost charges exposed D q k n p outside tailSeed base program C' hclass' test)

/-- **In-Memory Store Instance (also the browser page's `in-memory-fallback` where the browser
has no origin-private file system; not persistent across reload)**:
discharges `wc` unconditionally via `inMemoryPairKeyStore_contractLive` (42 explicit `Prop` hypotheses). -/
theorem privacy_browser_page_release_inMemoryStore
    (U : List RealCompiledPayment) (c0 : RealCompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a.toCompiledPayment ≠ anyPub b.toCompiledPayment))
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
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zZeroize : ZeroizingArray32ZeroizeRow)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (s0 : Store)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ r ∈ U, ∀ material key, r.allocateWeights material key = true)
    (evaluation_total : ∀ r ∈ U, ∀ query, r.allocateEvaluation query = true)
    (returned : ∀ r ∈ U, I3.CompileReturn32 r.payment r.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ r ∈ U, ∀ t, (r.data t).available = A t)
    (rngCap : Nat → Nat)
    (availTail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((U.map RealCompiledPayment.toCompiledPayment).map
        (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U_cp := U.map RealCompiledPayment.toCompiledPayment
    let c0_cp := c0.toCompiledPayment
    let h0_cp : c0_cp ∈ U_cp := List.mem_map_of_mem h0
    let U' := U_cp.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0_cp
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0_cp
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_returned U returned) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_weights_total U weights_total) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        (realCompiledPayment_evaluation_total U evaluation_total) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (realCompiledPayment_hmu U) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U_cp realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (realCompiledPayment_hnu U) _ (anyTable_mem U' i))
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
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 inMemoryPairKeyStore (schedAvail A rngCap availTail) failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) (fun _ : Unit => true) (fun _ : Unit => ()) C 0 ()
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (pairStoreSeen s0).card :=
  dist_mass_congr_le_rel2 _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (privacy_rust_page_release_inMemoryStore U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
      sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
      hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
      s0 hAlloc57 halloc havail8 weights_total evaluation_total returned A hA rngCap availTail failure
      ownWallet ownEffects cost charges exposed D q k n p outside tailSeed base program C' hclass' test)

end PTOP.R2L.Rel2
end
