import PlatformWord
import W32iStdRowsNoPlatform
import FixStorePrivacy
import FixStoreSat

/-! Platform-free headlines (`gm-w32i` Part 4): platform argument discharged unconditionally
    by `platformWord_holds`; zero `System.Platform.numBits` hypothesis in any statement. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

namespace PTOP.R2L.W32i
private abbrev Wire := ManySpend.AttSampler.Wire

section FixStorePrivacy_Section
open PTOP.R2L.FixStore
open scoped BigOperators
open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PTOP PTOP.Quick PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.R2L.Repair PTOP.R2L.Final
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2
open ManySpend.Own3 ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.CampaignSplice
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy

theorem privacy_many_payments_emitted_rust_general_store
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (mapRow : I3.StdArrayMapPointwise19)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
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
    (S : Type)
    (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State)
    (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (hseen0 : (seen s0).card ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun k : Fin 8 => A k.val)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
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
          mu nu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
          walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let effLive : Nat → Bool := fun i => callLive i && ioOk
        let C_live := skipDeadCalls effLive C 0
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedQuickCampaignObsStore U' fallback entry rel s0 stStore avail failure dupAbort env C d)))
          (L.mass (fun d => test (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d))))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
    := PTOP.R2L.FixStore.privacy_many_payments_emitted_rust_general_store
      U c0 h0 hdistinct platformWord_holds mapRow reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits hmapQ
      tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
      hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32 S s0
      stStore seen ioOk wc hseen0 hAlloc57 halloc havail8 weights_total evaluation_total
      returned A hA heg htg hg4 callLive avail havLive havDead failure dupAbort mu nu hmu hnu
      walletKeys ownWallet ownEffects cost charges exposed D q k n p hn1 hn outside tailSeed C
      hclass test

end FixStorePrivacy_Section

section FixStoreSat_Section
open PTOP.R2L.FixStore
open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Inhab3 PTOP.R2L.Repair PTOP.R2L.Final PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3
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

theorem privacy_two_exhibited_payments_inMemoryPairKeyStore
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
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
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (s0 : Store)
    (hs0 : s0.length ≤ 2^80)
    (ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 e1 e2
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
          std.toStdRows3.platformW (i2_tryReserveContents_of_c tryReserveContents) htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
          allSlotsSatRows_walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedQuickCampaignObsStore U' fallback entry rel s0
            inMemoryPairKeyStore (fun _ _ _ => true) failure true env C d)))
          (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
    := PTOP.R2L.FixStore.privacy_two_exhibited_payments_inMemoryPairKeyStore
      std.toStdRows3 mapRow reserve72 hco htz hrange hpair sortAdopted
      dedupAdopted revBits hmapQ tryReserveContents sortTotal dedupTotal intoIter mt1
      mt2 mt3 htry_arr hmap hclone hopt64 hunwrap zRow wrap32 wrap64
      row32 row64 hasref32 hAlloc57 halloc havail8 e1 e2 ownEffects s0 hs0 ownWallet cost
      charges exposed D q k n p hn1 hn outside tailSeed failure C hclass test

theorem privacy_two_exhibited_payments_nonceLedger_simFs
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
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
    (hresName : ∀ n : Array U8 32#usize, ∃ fn, reservation_name n = ok fn)
    (hresInj : ∀ n1 n2 : State, ∀ fn,
    reservation_name (sourceState n1) = ok fn →
    reservation_name (sourceState n2) = ok fn → n1 = n2)
    (ioOk : Bool)
    (l0 : NonceLedger SimFsState Unit SimFsErr SimFsErr)
    (hl0 : (Finset.univ.filter fun n : State => ∃ fn ∈ l0.fs, reservation_name (sourceState n) = ok fn).card ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun _ _ => true)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 e1 e2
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
          std.toStdRows3.platformW (i2_tryReserveContents_of_c tryReserveContents) htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 e1 e2) _ (anyTable_mem U' i))
          allSlotsSatRows_walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let effLive : Nat → Bool := fun i => callLive i && ioOk
        let C_live := skipDeadCalls effLive C 0
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedQuickCampaignObsStore U' fallback entry rel l0
            (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore (simLedgerFs ioOk))
            avail failure true env C d)))
          (L.mass (fun d => test (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d))))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
    := PTOP.R2L.FixStore.privacy_two_exhibited_payments_nonceLedger_simFs
      std.toStdRows3 mapRow reserve72 hco htz hrange hpair sortAdopted
      dedupAdopted revBits hmapQ tryReserveContents sortTotal dedupTotal intoIter mt1
      mt2 mt3 htry_arr hmap hclone hopt64 hunwrap zRow wrap32 wrap64
      row32 row64 hasref32 hresName hresInj ioOk l0 hl0 hAlloc57 halloc havail8 e1 e2
      ownEffects callLive avail havLive havDead failure ownWallet cost charges exposed D q k n
      p hn1 hn outside tailSeed C hclass test

end FixStoreSat_Section

end PTOP.R2L.W32i
