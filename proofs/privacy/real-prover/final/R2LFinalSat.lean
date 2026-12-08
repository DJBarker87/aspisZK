import R2LFinalTheorem
import R2LPAllSatRows

/-!
# R2LFinalSat — Joint Satisfiability Instantiation on the Two Exhibited Payments

Instantiates `PTOP.R2L.Final.privacy_many_payments_emitted_rust` on the concrete two-payment
universe `[allSlotsSatWithdrawal std andW e1, allSlotsSatTransfer std andT e2]` (both `.S2`
payments with `fee_amount = 1#u32`), fixed real model guards (`realModelEarlyGuard`,
`realModelTraceGuard`, `realModelGuard4`, `realModelNonDegenerateCheck`), wire serializer
`payloadSerializer compactProofVecOfPublication`, `A := fun _ _ => true`,
`mu := PTOP.Satisfier.walletMu`, `nu := PTOP.Satisfier.walletNu`, and
`stStore := PTOP.R2L.Repair.modelNonceStore`.

Jointly discharges:
- `U`, `c0`, `h0`, `hdistinct` (distinct public inputs: Withdrawal vs PrivateTransfer),
- `returned` (`I3.CompileReturn32` on both concrete payments),
- `weights_total`, `evaluation_total`, `hA`, `heg`, `htg`, `hg4`,
- `hmu`, `hnu`, `walletKeys` (`KeysProduct55`),
- `stStore`, `hres_agree` (`modelNonceStore_res_agree`),
- `platform`, `rangeRow`, `mapId`, `hopt32`, `optBranch` (derived from `std : StdRows3`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.Final

open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Inhab3 PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2
open ManySpend.Own3 ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.MsFinal.randCampaignLaw ManySpend.MsFinal.relSpecOfProto
  ManySpend.Join2.statementEnv compactProofVecOfPublication

private abbrev Wire := ManySpend.AttSampler.Wire

/-- **Two-Exhibited-Payments Instantiation of `privacy_many_payments_emitted_rust`**:
Demonstrates joint satisfiability of the payment universe, distinct public inputs,
`CompileReturn32` on each listed payment, fixed real model guards, allocation flags,
wallet law (`KeysProduct55`), and nonce-store agreement (`hres_agree`, witnessed by
`modelNonceStore`) on `[allSlotsSatWithdrawal, allSlotsSatTransfer]` (both `fee_amount = 1#u32`). -/
theorem privacy_two_exhibited_payments_emitted_rust
    -- Compiler-inhabitation stdlib bundle (supplies `platform`, `optBranch`
    -- plus the 4 compiler-only rows `all`, `any`, `amap`, `chunks`)
    (std : StdRows3)
    -- Remaining adopted Rust stdlib rows (10)
    (mapRow : I3.StdArrayMapPointwise19)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    -- New monomorphic Rust stdlib & `zeroize` rows (16 + wrap32/wrap64)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    -- Finite host allocation success (3)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    -- Base source effects & campaign/environment parameters
    (e1 e2 ownEffects : Compile.SourceEffects)
    (st0 ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((allSlotsSatRows std e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std e1 e2
    let c0 := allSlotsSatWithdrawal std e1
    let h0 := allSlotsSatRows_h0 std e1 e2
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      std.platformW (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_returned std e1 e2) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_weights_total std e1 e2) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_evaluation_total std e1 e2) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std e1 e2) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std e1 e2) _ (anyTable_mem U' i))
      allSlotsSatRows_walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore
      (fun _ _ => true)
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 modelNonceStore
        (fun _ _ => true) failure env C d)))
      (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  privacy_many_payments_emitted_rust
    (allSlotsSatRows std e1 e2)
    (allSlotsSatWithdrawal std e1)
    (allSlotsSatRows_h0 std e1 e2)
    (allSlotsSatRows_hdistinct std e1 e2)
    std.platformW mapRow reserve72
    hco htz hrange hpair sortAdopted dedupAdopted std.branch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    modelNonceStore modelNonceStore_res_agree
    hAlloc57 halloc havail8
    (allSlotsSatRows_weights_total std e1 e2)
    (allSlotsSatRows_evaluation_total std e1 e2)
    (allSlotsSatRows_returned std e1 e2)
    (fun _ _ => true)
    (allSlotsSatRows_hA std e1 e2)
    (allSlotsSatRows_heg std e1 e2)
    (allSlotsSatRows_htg std e1 e2)
    (allSlotsSatRows_hg4 std e1 e2)
    PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
    (allSlotsSatRows_hmu std e1 e2)
    (allSlotsSatRows_hnu std e1 e2)
    allSlotsSatRows_walletKeys
    st0 ownWallet ownEffects cost charges exposed D q k n p hn1 hn hstore
    outside tailSeed failure C hclass test

#print axioms privacy_two_exhibited_payments_emitted_rust

end PTOP.R2L.Final
end
