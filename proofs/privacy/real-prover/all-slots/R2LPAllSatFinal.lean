import R2LPAllCampaign
import R2LPAllSatRows

/-! Instantiation of `ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots`
at the exhibited concrete two-payment universe `[allSlotsSatWithdrawal, allSlotsSatTransfer]`
with FIXED `realModelEarlyGuard`, `realModelTraceGuard`, `realModelGuard4`, and
`realModelNonDegenerateCheck`, discharging all universe (`U`, `c0`, `h0`, `hdistinct`,
`returned`, `weights_total`, `evaluation_total`, `hA`, `heg`, `htg`, `hg4`, `hmu`, `hnu`)
and `walletKeys` hypotheses jointly. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.Quick.AllSlots

open PTOP.Quick PTOP.R2L PTOP.R2L.Inhab3 PTOP.R2L.Repair PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2 ManySpend.Own3
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick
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

local notation "Wire" => attAdapter.Wire

theorem privacy_two_exhibited_payments_quick_real_allSlots
    (std : StdRows3)
    (reserve : I2.StdVecTryReserveExactContents)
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
    (tailSeed : WireMulti.Seed (compiledRows (anyTable ((allSlotsSatRows std e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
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
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      std.platformW reserve trailing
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
    let RPq := quickProviderAllSlots rows fallback entry side rel st0 blankStore
      (fun _ _ => true)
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
  privacy_many_payments_quick_real_allSlots
    (allSlotsSatRows std e1 e2)
    (allSlotsSatWithdrawal std e1)
    (allSlotsSatRows_h0 std e1 e2)
    (allSlotsSatRows_hdistinct std e1 e2)
    std.platformW reserve trailing
    (allSlotsSatRows_returned std e1 e2)
    (allSlotsSatRows_weights_total std e1 e2)
    (allSlotsSatRows_evaluation_total std e1 e2)
    (fun _ _ => true)
    (allSlotsSatRows_hA std e1 e2)
    (allSlotsSatRows_heg std e1 e2)
    (allSlotsSatRows_htg std e1 e2)
    (allSlotsSatRows_hg4 std e1 e2)
    PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
    (allSlotsSatRows_hmu std e1 e2)
    (allSlotsSatRows_hnu std e1 e2)
    allSlotsSatRows_walletKeys
    st0 ownWallet ownEffects cost charges serialize exposed
    D q k n p hn1 hn hstore outside tailSeed C hclass test

#print axioms privacy_two_exhibited_payments_quick_real_allSlots

end ManySpend.Quick.AllSlots
end
