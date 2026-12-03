import MultiCompiled
import Multi2Camp

/-! Final distinct-payments privacy theorem for a finite table of compiled
payments with distinct public inputs and one common wallet law, over every
campaign in `ManySpend.Camp.Class C q k n` with the model-verifier environment
`ManySpend.Camp.environment D`: distance ≤ (q + k + n) / 2^100, with no
analytic premise (all four `Applicability` fields including `coverSim`, plus
`horizon`, `budget`, `logHorizon`, `prefixFootprint` with explicit `T`, and
arithmetic are discharged). View excludes the attempt count. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.Multi2

open PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

local notation "Wire" => ManySpend2.AspisPublication.Publication

/-- Distinct-statement many-payment privacy for any finite table of compiled
payments (`schedule : List CompiledPayment`) with distinct public inputs and
one common wallet law, over every campaign `C` in `ManySpend.Camp.Class C q k n`
with `1 ≤ n ≤ 2^20`, empty initial/simulated wallets, and the model-verifier
environment `ManySpend.Camp.environment D`. No analytic premise remains. -/
theorem privacy_finite_compiled_schedule_class
    (schedule : List CompiledPayment)
    (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (weights_total : ∀ (i : Fin schedule.length) material key,
      schedule[i].effects.allocateWeights material key = true)
    (evaluation_total : ∀ (i : Fin schedule.length) query,
      schedule[i].effects.allocateEvaluation query = true)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ i : Fin schedule.length, schedule[i].effects.mu = mu)
    (hnu : ∀ i : Fin schedule.length, schedule[i].effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (initial simInitial : WalletStore)
    (hinit : initial.nonces.length = 0) (hsim : simInitial.nonces.length = 0)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.Camp.Class C q k n)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform range reserve
      mapRow optionEq andT andW trailing returned weights_total evaluation_total mu nu hmu hnu walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let env := @ManySpend.Camp.environment (ManySpend.Witness F) (MultiTable.Seed rows) D
    let MC := ManySpend.CampaignBound.monitorC q k n 0 (ManySpend.CampaignBound.inline C)
    let L := MultiCut.campaignLaw rows fallback entry side initial simInitial cost charges serialize exposed
      env n rest MC (PublicCampaign.walletLaw mu nu side.keys)
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      ((q + k + n : Nat) : ℚ) / 2^100 := by
  intro rows side RP env MC L
  exact multi_privacy_class rows fallback entry initial simInitial cost charges serialize exposed
    D q k n rest C side distinct hinit hsim hn1 hn hclass test

end ManySpend.Multi2
end
