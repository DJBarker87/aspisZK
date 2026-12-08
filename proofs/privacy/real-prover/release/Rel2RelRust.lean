import Rel2Defs
import Rel2NonceFile

/-!
# Rel2RelRust — Final Rust-Page Privacy Headlines (43 Explicit `Prop` Hypotheses)

Derives the final Rust-page release theorem family (`PTOP.R2L.Rel2.privacy_rust_page_release`,
`_rounded`, `_q100_n1`, `_q100_n20`, `_nonceFile`, `_inMemoryStore`) using:
- `RealCompiledPayment` (eliminating `heg`, `htg`, `hg4`, `hmu`, `hnu`),
- `schedAvail` (eliminating `havBelow`, `havFail`),
- one-clause `ZeroizingArray32ZeroizeRow` (derived from `ZeroizingArray32Row.zeroize_ok`),
- `intoIter : StdVecIntoIterU16` DISCHARGED unconditionally by `stdVecIntoIterU16_of_aeneas`,
- `htry_arr : StdTryFromSliceArrayRow` DISCHARGED unconditionally by `stdTryFromSliceArrayRow_of_aeneas`,
- the page's shipped fixed-size OPFS nonce-file store (`pageNonceFileStore`) and its
  in-memory fallback (`inMemoryPairKeyStore`).

Imports ONLY `Rel2Defs` and `Rel2NonceFile` (zero `WrapAspis` in the transitive import closure).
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
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList PvFinal

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Final Rust-Page Privacy Headline (Exact Unrounded Bound, 43 Explicit `Prop` Hypotheses) -/

theorem privacy_rust_page_release
    (U : List RealCompiledPayment) (c0 : RealCompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a.toCompiledPayment ≠ anyPub b.toCompiledPayment))
    -- Rust stdlib & zeroize library rows (19 Class A + 12 Class A7 = 31 rows;
    -- intoIter and htry_arr discharged from Aeneas.Std; zero PlatformWord64)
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
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 stStore (schedAvail A rngCap availTail) failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (seen s0).card :=
  PTOP.R2L.Fix32.privacy_rust_page_release
    (U.map RealCompiledPayment.toCompiledPayment) c0.toCompiledPayment (List.mem_map_of_mem h0)
    (realCompiledPayment_hdistinct U hdistinct)
    harrayMap reserve72 hco htz hrange hpair
    sortAdopted dedupAdopted optBranch revBits tryReserveContents sortTotal dedupTotal
    stdVecIntoIterU16_of_aeneas mt1 mt2 mt3 stdTryFromSliceArrayRow_of_aeneas
    hclone hopt64 hunwrap
    (zeroizingArray32Row_of_rows wrap32 row32 hasref32 zZeroize)
    wrap32 wrap64 row32 row64 hasref32
    S UA s0 stStore seen availState ioOk ioNext wc
    hAlloc57 halloc havail8
    (realCompiledPayment_weights_total U weights_total)
    (realCompiledPayment_evaluation_total U evaluation_total)
    (realCompiledPayment_returned U returned)
    A (realCompiledPayment_hA U A hA)
    (realCompiledPayment_heg U) (realCompiledPayment_htg U) (realCompiledPayment_hg4 U)
    (realCompiledPayment_hmu U) (realCompiledPayment_hnu U)
    rngCap (schedAvail A rngCap availTail)
    (schedAvail_below A rngCap availTail) (schedAvail_fail A rngCap availTail) failure
    ownWallet ownEffects cost charges exposed D q k n p outside tailSeed base program C' hclass' test

/-! ## 2. Rounded & `q = 2^100` Evaluated Corollaries (Rust Page) -/

theorem privacy_rust_page_release_rounded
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
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 stStore (schedAvail A rngCap availTail) failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 :=
  le_trans
    (privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
      sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
      hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA rngCap availTail failure ownWallet ownEffects cost charges
      exposed D q k n p outside tailSeed base program C' hclass' test)
    (releasePrivacyBound_le_rounded q k n p (seen s0).card hn1 hn hseen0)

theorem privacy_rust_page_release_q100_n1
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
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 stStore (schedAvail A rngCap availTail) failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      1001 / (1000 * 2 ^ 59) :=
  le_trans
    (privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
      sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
      hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA rngCap availTail failure ownWallet ownEffects cost charges
      exposed D (2 ^ 100) 0 1 0 outside tailSeed base program C' hclass' test)
    (le_of_lt (releasePrivacyBound_q100_n1 (seen s0).card hseen0).2.1)

theorem privacy_rust_page_release_q100_n20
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
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 stStore (schedAvail A rngCap availTail) failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      103 / (100 * 2 ^ 39) :=
  le_trans
    (privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
      sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
      hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA rngCap availTail failure ownWallet ownEffects cost charges
      exposed D (2 ^ 100) 0 (2 ^ 20) 0 outside tailSeed base program C' hclass' test)
    (le_of_lt (releasePrivacyBound_q100_n20 (seen s0).card hseen0).2.1)

/-! ## 3. Store Instances (Rust Page): Shipped OPFS Nonce File & In-Memory Fallback -/

theorem privacy_rust_page_release_nonceFile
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
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 (pageNonceFileStore K writeFlushOk recordHitDisk)
        (schedAvail A rngCap availTail) failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A)
          (pageNonceFileIoOk K writeFlushOk) (pageNonceFileIoNext K) C 0 (pageNonceFileAvailState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (pageNonceFileSeen s0).card :=
  privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
    hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
    sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
    hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
    PageNonceFileState (Nat × Bool) s0
    (pageNonceFileStore K writeFlushOk recordHitDisk)
    pageNonceFileSeen pageNonceFileAvailState
    (pageNonceFileIoOk K writeFlushOk) (pageNonceFileIoNext K)
    (pageNonceFileStore_contractLive K writeFlushOk recordHitDisk)
    hAlloc57 halloc havail8 weights_total evaluation_total returned A hA rngCap availTail failure
    ownWallet ownEffects cost charges exposed D q k n p outside tailSeed base program C' hclass' test

/-- In-memory store instance (also the browser page's `in-memory-fallback` when OPFS is absent). -/
theorem privacy_rust_page_release_inMemoryStore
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
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 inMemoryPairKeyStore (schedAvail A rngCap availTail) failure true platformWord_holds env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) (fun _ : Unit => true) (fun _ : Unit => ()) C 0 ()
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (pairStoreSeen s0).card :=
  privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
    hrange hpair sortAdopted dedupAdopted optBranch revBits tryReserveContents
    sortTotal dedupTotal mt1 mt2 mt3 hclone hopt64
    hunwrap zZeroize wrap32 wrap64 row32 row64 hasref32
    Store Unit s0 inMemoryPairKeyStore pairStoreSeen (fun _ => ()) (fun _ => true) (fun _ => ())
    inMemoryPairKeyStore_contractLive
    hAlloc57 halloc havail8 weights_total evaluation_total returned A hA rngCap availTail failure
    ownWallet ownEffects cost charges exposed D q k n p outside tailSeed base program C' hclass' test

end PTOP.R2L.Rel2
end
