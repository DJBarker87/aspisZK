import CampOwnCover
import JoinAllPayPayment

/-! Unconditional arbitrary-initial-store form of many-payment privacy for every
compiled payment, with own proving enabled (`CBounded C q k n p`,
`Pw = providerReadCap = 28423216`) and NO size bound on `st0.nonces.length`:
distance `≤ (q + k + n + p) / 2^100 + 96 * n * st0.nonces.length / 2^190`,
zero analytic premises. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
noncomputable section
namespace ManySpend.CampOwn.AllPay
open PTOP.R2L PTOP.Satisfier
open V1Close HonestCall HonestCall.Rev2 PVSim.Causal ManySpend.AdaptivePublic ManySpend.FiniteLaw ManySpend.AttPublicCut
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.OnePayment.AllPay.protocol ManySpend.OnePayment.AllPay.witness

variable (effects : Compile.SourceEffects) (payment : I3.Payment32) (compiled : I1.Compilation)
  (st0 ownWallet : WalletStore)
local notation "M" => Compile.compiledSourceModel effects payment compiled
local notation "P" => ManySpend.OnePayment.AllPay.protocol effects payment compiled
local notation "w" => ManySpend.OnePayment.AllPay.witness effects payment compiled
local notation "ready" => ManySpend.OnePayment.AllPay.ready effects
local notation "Wire" => ManySpend.AttSampler.Wire

/-- Every compiled payment, own proving enabled (`CBounded C q k n p`,
`Pw = providerReadCap`), completely arbitrary initial wallet store `st0`:
distance `≤ (q + k + n + p) / 2^100 + 96 * n * st0.nonces.length / 2^190`,
zero analytic premises. -/
theorem repeated_covered_unbounded_store
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 payment compiled)
    (weights_total : ∀ material key, effects.allocateWeights material key = true)
    (evaluation_total : ∀ query, effects.allocateEvaluation query = true)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) PTOP.AspisPrivacyCertificate62.nonceKey63 effects.mu 190 effects.nu)
    (serialize : Serializer8) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (rest : ManySpend.PublicCampaign.Rest (M).pivot (P).g (P).base (P).words (protocolLayout P)
      (P).tower (P).ext (P).terminal (P).queryPoint (P).foldPoint)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let side := ManySpend.Join.AllPay.payment_side_at_wallet effects payment compiled st0 platform range
      reserve mapRow optionEq andT andW trailing returned weights_total evaluation_total walletKeys 0 (le_refl 0)
    let RP := AttProvider.provider (M).pivot (P).g (P).base (P).words (protocolLayout P) (P).tower (P).ext
      (P).terminal (P).queryPoint (P).foldPoint (P).earlyGuard (P).traceGuard (P).guard4 (P).domain
      effects.allocateWeights effects.allocateEvaluation serialize
      (fun _ => sourceVariant P effects.allocateWeights effects.allocateEvaluation
        (ManySpend.OnePayment.start w (M).publicInput st0))
      (fun x _ => ready x) (ManySpend.OnePayment.family w) (ManySpend.OnePayment.policy (M).publicInput)
      side.familyTyped side.familyValid side.allocation st0 st0 cost charges exposed
    let env := ManySpend.CampOwn.environment P effects.allocateWeights effects.allocateEvaluation
      serialize ownWallet D
    let law := ManySpend.PublicCampaign.law (M).pivot (P).g (P).base (P).words (protocolLayout P)
      (P).tower (P).ext (P).terminal (P).queryPoint (P).foldPoint
      (AttPublicCampaign.commonCarrier (M).pivot (P).g (P).base (P).words (protocolLayout P)
        (P).tower (P).ext (P).terminal (P).queryPoint (P).foldPoint RP env n rest
        (ManySpend.PublicCampaign.walletLaw effects.mu effects.nu side.keys)
        (candU P effects.allocateWeights effects.allocateEvaluation serialize
          (ManySpend.OnePayment.start w (M).publicInput st0) ready
          (ManySpend.OnePayment.family w) (ManySpend.OnePayment.policy (M).publicInput)
          side.familyTyped side.familyValid side.allocation st0 st0 cost charges exposed
          (ManySpend.OnePayment.start w (M).publicInput st0) env n rest C) C)
      n rest (ManySpend.PublicCampaign.walletLaw effects.mu effects.nu side.keys)
    distributionDistance
      (law.mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      (law.mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      (ManySpend.CampOwn.work q k n p : ℚ) / 2^100 +
        96 * (n : ℚ) * (st0.nonces.length : ℚ) / 2^190 := by
  intro side RP env law
  exact ManySpend.CampOwn.repeated_unbounded_store_covered_of_side P effects.allocateWeights
    effects.allocateEvaluation serialize w (M).publicInput st0 ownWallet ready effects.mu effects.nu
    side cost charges exposed D q k n p rest C hn1 hn hclass test

end ManySpend.CampOwn.AllPay
end
