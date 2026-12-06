import MultiCompiled
import MainMultiOwnCore

/-! Unified many-payment privacy theorem combining:
(1) `Multi2`: finite table of compiled payments with distinct public inputs
    and one common wallet law (`MultiTable.provider`, `Multi2Cover`);
(2) `CampOwn`: own proving enabled via the row-dispatched honest prover
    (`Pw = providerReadCap = 28423216`) for every campaign in
    `ManySpend.CampOwn.Class C q k n p` (`CBounded C q k n p`);
(3) arbitrary initial wallet store `st0 : WalletStore` (`st0.nonces.length ≤ 2^80`
    for `(q + k + n + p) / 2^100`, and unconditional with `+ 96 * n * st0.nonces.length / 2^190`);
(4) contract metric, zero analytic premises.
View is `ManySpend2.AspisPublication.Publication` (without attempt index;
attempt-indexed `AttSampler.Wire` is proved for a single compiled payment in
`ManySpend.CampOwn.AllPay.repeated_covered`). -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.Main

open PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.Multi2 V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

local notation "Wire" => ManySpend2.AspisPublication.Publication

/-- Unified many-payment privacy theorem: finite table of compiled payments with
distinct public inputs (`Multi2`), own proving enabled (`CampOwn.Class C q k n p`),
arbitrary initial wallet store `st0` with `st0.nonces.length ≤ 2^80`, bound in the
contract's metric `(q + k + n + p) / 2^100`, zero analytic premises. -/
theorem privacy_finite_compiled_schedule_own_store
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
    (st0 ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform range reserve
      mapRow optionEq andT andW trailing returned weights_total evaluation_total mu nu hmu hnu walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side st0 st0 cost charges serialize exposed
    let env := environment rows fallback serialize ownWallet D
    let L := MultiCut.campaignLaw rows fallback entry side st0 st0 cost charges serialize exposed
      env n rest C (PublicCampaign.walletLaw mu nu side.keys)
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      (ManySpend.CampOwn.work q k n p : ℚ) / 2^100 := by
  intro rows side RP env L
  exact multiOwn_bounded_store rows fallback entry st0 ownWallet cost charges serialize exposed
    D q k n p rest C side distinct hn1 hn hstore hclass test

end ManySpend.Main
end
