import MsFinalRand
import MsFinalAvail
import MsFinal2Env
import MsFinal2TwoRows

/-! Concrete two-payment instance of `ManySpend.MsFinal.privacy_many_payments`
at `U = twoExhibitedPayments std e1 e2` (one withdrawal, one private transfer,
distinct public inputs, `anyTable U = U` of length 2).
Only library/platform hypotheses left: `StdRows3`, `StdVecReserveContents`,
`StdU16TrailingZerosAdopted16Nov` (rows 1-3 of `StdRows3` and `StdArrayMapIdentityM31`
are derived from `StdRows3`). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MsFinal2

open PTOP.R2L PTOP.R2L.Inhab3 PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Own3
open ManySpend.MsFinal
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

local notation "Wire" => ManySpend.AttSampler.Wire

/-- Concrete many-payment privacy theorem at `U = twoExhibitedPayments std e1 e2`
(one withdrawal, one private transfer, distinct public inputs, `anyTable U = U` of length 2).
At `parse = ManySpend2.AspisPublication.fullParser`, `env` is definitionally equal to
`Join2.statementEnv` (`MsFinal2EnvEq.statementEnvWithParser_fullParser_eq`).
Only library/platform hypotheses left: `StdRows3`, `StdVecReserveContents`,
`StdU16TrailingZerosAdopted16Nov` (rows 1-3 of `StdRows3` and `StdArrayMapIdentityM31`
are derived from `StdRows3`). -/
theorem privacy_two_exhibited_payments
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
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (twoExhibitedPayments std andT andW e1 e2))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := twoExhibitedPayments std andT andW e1 e2
    let c0 := exhibitedWithdrawal std andW e1
    let h0 := exhibitedWithdrawal_mem std andT andW e1 e2
    let schedule := anyTable U
    let fallback := anyFallback U c0 h0
    let entry := anyEntry U c0 h0
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      std.platformW std.range reserve (stdRows3_mapRow std) std.optEq andT andW trailing
      (fun i => twoExhibitedPayments_returned std andT andW e1 e2 _ (anyTable_mem U i))
      (fun i => twoExhibitedPayments_weights_total std andT andW e1 e2 _ (anyTable_mem U i))
      (fun i => twoExhibitedPayments_evaluation_total std andT andW e1 e2 _ (anyTable_mem U i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => twoExhibitedPayments_mu std andT andW e1 e2 _ (anyTable_mem U i))
      (fun i => twoExhibitedPayments_nu std andT andW e1 e2 _ (anyTable_mem U i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RP := providerWithA attAdapter rows fallback entry side rel st0 blankStore
      (fun _ _ => true) cost charges serialize exposed
    let env := statementEnvWithParser attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D parse
      attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  intro U c0 h0 schedule fallback entry rows distinct side rel RP env ownLaw L
  have hRP : RP = MsFinal.provider attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed :=
    providerWithA_eq_provider attAdapter rows fallback entry side rel st0 blankStore (fun _ _ => true)
      cost charges serialize exposed (anyReady_const U (fun _ _ => true) (twoExhibitedPayments_avail_true std andT andW e1 e2))
  rw [hRP]
  exact multiOwn_rand_emptySim_bounded_of_env attAdapter rows fallback entry st0 blankStore cost charges
    serialize exposed env q k n p outside tailSeed C side rel distinct rfl
    (statementEnvWithParser_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D parse attOwnReplyNoCount)
    (statementEnvWithParser_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D parse attOwnReplyNoCount)
    hn1 hn hstore ownLaw hclass test

end ManySpend.MsFinal2
end
