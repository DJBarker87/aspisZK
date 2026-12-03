import MsFinalRand
import MfFixAvail
import MsFinal2Env
import MfFixTwoRows

/-! Concrete two-payment instances of `ManySpend.MfFix.privacy_many_payments`
(bounded store `st0.nonces.length ≤ 2^80`) and `privacy_many_payments_unbounded`
at `U = twoExhibitedPaymentsG std andT andW e1 e2`:
- one relayer withdrawal + one relayer private transfer, BOTH with non-zero relayer
  fee (`fee_amount = 1#u32`, `fee_payout_token_account = oneBytes32`, `MfFixNonzeroFee`),
- explicit public guards `concreteEarlyGuard`, `concreteTraceGuard`, `concreteGuard4`
  (all `fun _ => true`) matching the exhibited effects, passed to `providerWithAG`,
- proved pairwise distinct public inputs (`twoExhibitedPaymentsG_pairwise`), so
  `anyTable U = U` and `(anyTable U).length = 2` (no payment dropped). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MfFix

open PTOP.R2L PTOP.R2L.Inhab3 PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Own3
open ManySpend.MsFinal ManySpend.MsFinal2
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

/-- Concrete many-payment privacy theorem (bounded starting store `st0.nonces.length ≤ 2^80`)
at `U = twoExhibitedPaymentsG std andT andW e1 e2` (one withdrawal, one private transfer,
both with non-zero relayer fee `fee_amount = 1#u32`, pairwise distinct public inputs so
`anyTable U = U` of length 2, and explicit concrete public guards `concreteEarlyGuard`,
`concreteTraceGuard`, `concreteGuard4` passed to `providerWithAG`).
At `parse = ManySpend2.AspisPublication.fullParser`, `env` equals `Join2.statementEnv`
(`MsFinal2EnvEq.statementEnvWithParser_fullParser_eq`). -/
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
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (twoExhibitedPaymentsG std andT andW e1 e2))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := twoExhibitedPaymentsG std andT andW e1 e2
    let c0 := exhibitedWithdrawalG std andW e1
    let h0 := exhibitedWithdrawalG_mem std andT andW e1 e2
    let schedule := anyTable U
    let fallback := anyFallback U c0 h0
    let entry := anyEntry U c0 h0
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      std.platformW std.range reserve (stdRows3_mapRow std) std.optEq andT andW trailing
      (fun i => twoExhibitedPaymentsG_returned std andT andW e1 e2 _ (anyTable_mem U i))
      (fun i => twoExhibitedPaymentsG_weights_total std andT andW e1 e2 _ (anyTable_mem U i))
      (fun i => twoExhibitedPaymentsG_evaluation_total std andT andW e1 e2 _ (anyTable_mem U i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => twoExhibitedPaymentsG_mu std andT andW e1 e2 _ (anyTable_mem U i))
      (fun i => twoExhibitedPaymentsG_nu std andT andW e1 e2 _ (anyTable_mem U i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RP := providerWithAG attAdapter rows fallback entry side rel st0 blankStore
      (fun _ _ => true) concreteEarlyGuard concreteTraceGuard concreteGuard4
      cost charges serialize exposed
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
  have _ := twoExhibitedPaymentsG_table_length std andT andW e1 e2
  intro U c0 h0 schedule fallback entry rows distinct side rel RP env ownLaw L
  have hRP : RP = MsFinal.provider attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed :=
    providerWithAG_eq_provider attAdapter rows fallback entry side rel st0 blankStore
      (fun _ _ => true) concreteEarlyGuard concreteTraceGuard concreteGuard4
      cost charges serialize exposed
      (anyReady_const U (fun _ _ => true) (twoExhibitedPaymentsG_avail_true std andT andW e1 e2))
      (anyEarlyGuard_const U concreteEarlyGuard (twoExhibitedPaymentsG_earlyGuard std andT andW e1 e2))
      (anyTraceGuard_const U concreteTraceGuard (twoExhibitedPaymentsG_traceGuard std andT andW e1 e2))
      (anyGuard4_const U concreteGuard4 (twoExhibitedPaymentsG_guard4 std andT andW e1 e2))
  rw [hRP]
  exact multiOwn_rand_emptySim_bounded_of_env attAdapter rows fallback entry st0 blankStore cost charges
    serialize exposed env q k n p outside tailSeed C side rel distinct rfl
    (statementEnvWithParser_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D parse attOwnReplyNoCount)
    (statementEnvWithParser_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D parse attOwnReplyNoCount)
    hn1 hn hstore ownLaw hclass test

/-- Unbounded-store concrete two-payment privacy theorem at
`U = twoExhibitedPaymentsG std andT andW e1 e2` (non-zero relayer fee `fee_amount = 1#u32`,
pairwise distinct public inputs, concrete public guards `concreteEarlyGuard`,
`concreteTraceGuard`, `concreteGuard4` passed to `providerWithAG`). -/
theorem privacy_two_exhibited_payments_unbounded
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
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (twoExhibitedPaymentsG std andT andW e1 e2))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := twoExhibitedPaymentsG std andT andW e1 e2
    let c0 := exhibitedWithdrawalG std andW e1
    let h0 := exhibitedWithdrawalG_mem std andT andW e1 e2
    let schedule := anyTable U
    let fallback := anyFallback U c0 h0
    let entry := anyEntry U c0 h0
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      std.platformW std.range reserve (stdRows3_mapRow std) std.optEq andT andW trailing
      (fun i => twoExhibitedPaymentsG_returned std andT andW e1 e2 _ (anyTable_mem U i))
      (fun i => twoExhibitedPaymentsG_weights_total std andT andW e1 e2 _ (anyTable_mem U i))
      (fun i => twoExhibitedPaymentsG_evaluation_total std andT andW e1 e2 _ (anyTable_mem U i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => twoExhibitedPaymentsG_mu std andT andW e1 e2 _ (anyTable_mem U i))
      (fun i => twoExhibitedPaymentsG_nu std andT andW e1 e2 _ (anyTable_mem U i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RP := providerWithAG attAdapter rows fallback entry side rel st0 blankStore
      (fun _ _ => true) concreteEarlyGuard concreteTraceGuard concreteGuard4
      cost charges serialize exposed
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
      ((q + k + n + p : Nat) : ℚ) / 2^100 +
        96 * (n : ℚ) * (st0.nonces.length : ℚ) / 2^190 := by
  have _ := twoExhibitedPaymentsG_table_length std andT andW e1 e2
  intro U c0 h0 schedule fallback entry rows distinct side rel RP env ownLaw L
  have hRP : RP = MsFinal.provider attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed :=
    providerWithAG_eq_provider attAdapter rows fallback entry side rel st0 blankStore
      (fun _ _ => true) concreteEarlyGuard concreteTraceGuard concreteGuard4
      cost charges serialize exposed
      (anyReady_const U (fun _ _ => true) (twoExhibitedPaymentsG_avail_true std andT andW e1 e2))
      (anyEarlyGuard_const U concreteEarlyGuard (twoExhibitedPaymentsG_earlyGuard std andT andW e1 e2))
      (anyTraceGuard_const U concreteTraceGuard (twoExhibitedPaymentsG_traceGuard std andT andW e1 e2))
      (anyGuard4_const U concreteGuard4 (twoExhibitedPaymentsG_guard4 std andT andW e1 e2))
  rw [hRP]
  exact multiOwn_rand_emptySim_unbounded_of_env attAdapter rows fallback entry st0 blankStore cost charges
    serialize exposed env q k n p outside tailSeed C side rel distinct rfl
    (statementEnvWithParser_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D parse attOwnReplyNoCount)
    (statementEnvWithParser_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D parse attOwnReplyNoCount)
    hn1 hn ownLaw hclass test

end ManySpend.MfFix
end
