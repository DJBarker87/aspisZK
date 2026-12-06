import QuickManySpendReal
import MsFinal2TwoRows
import QuickSatRows

/-! Concrete two-payment instantiation of `ManySpend.Quick.privacy_many_payments_quick_real`
at `U = quickSatRows std andT andW e1 e2` (`[quickSatWithdrawal, quickSatTransfer]`,
both with non-zero relayer fee `fee_amount = 1#u32` and real model guards
`realModelTraceGuard`, `realModelGuard4`).

NOTE: This file imports `QuickManySpendReal` (which exceeds `-M5000` on its own) and is
NOT compiled in `gm-quicksat`; the landing lead's clean build compiles it. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.QuickSat

open PTOP.Quick PTOP.R2L PTOP.R2L.Inhab3 PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2 ManySpend.Own3
open ManySpend.MsFinal ManySpend.MsFinal2 ManySpend.MfFix ManySpend.Quick
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.MsFinal.randCampaignLaw ManySpend.MsFinal.relSpecOfProto
  ManySpend.Join2.statementEnv

local notation "Wire" => ManySpend.AttSampler.Wire

theorem privacy_two_exhibited_payments_quick_real
    (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (reserve : I2.StdVecReserveContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (st0 ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable ((quickSatRows std andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := quickSatRows std andT andW e1 e2
    let c0 := quickSatWithdrawal std andW e1
    let h0 := quickSatRows_h0 std andT andW e1 e2
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      std.platformW std.range reserve (stdRows3_mapRow std) std.optEq andT andW trailing
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
        (quickSatRows_returned std andT andW e1 e2) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
        (quickSatRows_weights_total std andT andW e1 e2) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
        (quickSatRows_evaluation_total std andT andW e1 e2) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (quickSatRows_hmu std andT andW e1 e2) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (quickSatRows_hnu std andT andW e1 e2) _ (anyTable_mem U' i))
      quickSatRows_walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RPq := quickProvider rows fallback entry side rel st0 blankStore
      (fun _ _ => true) quickSatEarlyGuard
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RPq env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  privacy_many_payments_quick_real
    (quickSatRows std andT andW e1 e2)
    (quickSatWithdrawal std andW e1)
    (quickSatRows_h0 std andT andW e1 e2)
    (quickSatRows_hdistinct std andT andW e1 e2)
    std.platformW std.range reserve (stdRows3_mapRow std) std.optEq andT andW trailing
    (quickSatRows_returned std andT andW e1 e2)
    (quickSatRows_weights_total std andT andW e1 e2)
    (quickSatRows_evaluation_total std andT andW e1 e2)
    (fun _ _ => true)
    (quickSatRows_hA std andT andW e1 e2)
    quickSatEarlyGuard
    (quickSatRows_heg std andT andW e1 e2)
    (quickSatRows_htg std andT andW e1 e2)
    (quickSatRows_hg4 std andT andW e1 e2)
    PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
    (quickSatRows_hmu std andT andW e1 e2)
    (quickSatRows_hnu std andT andW e1 e2)
    quickSatRows_walletKeys
    st0 ownWallet ownEffects cost charges serialize exposed
    D q k n p hn1 hn hstore outside tailSeed C hclass test

#print axioms privacy_two_exhibited_payments_quick_real

end ManySpend.QuickSat
end
