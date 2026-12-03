import MsFinalRand
import MfFixAvail
import Join2Env

/-! Final unified many-payment privacy theorem (`ManySpend.MfFix.privacy_many_payments`,
bounded starting store `st0.nonces.length ≤ 2^80`) with AUDIT 16 fixes:
- Explicit public guard parameters `(eg, tg, g4)` shared across `U` and passed to
  the simulator `providerWithAG` (never read from a looked-up row).
- Pairwise distinct public inputs on `U` (`hdistinct`), ensuring no payment is
  dropped (`anyTable U = U`, `(anyTable U).length = U.length`). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MfFix

open PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2 ManySpend.Own3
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

/-- Final many-payment privacy theorem (bounded starting store `st0.nonces.length ≤ 2^80`),
with explicit public availability `A`, explicit public guards `(eg, tg, g4)`, and pairwise
distinct public inputs on `U`. -/
theorem privacy_many_payments
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool) (g4 : PublicChallenges7 → Bool)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = eg)
    (htg : ∀ c ∈ U, c.effects.traceGuard = tg)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = g4)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable U)))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let schedule := anyTable U
    let fallback := anyFallback U c0 h0
    let entry := anyEntry U c0 h0
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform range reserve
      mapRow optionEq andT andW trailing (fun i => returned _ (anyTable_mem U i))
      (fun i => weights_total _ (anyTable_mem U i)) (fun i => evaluation_total _ (anyTable_mem U i))
      mu nu (fun i => hmu _ (anyTable_mem U i)) (fun i => hnu _ (anyTable_mem U i)) walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RP := providerWithAG attAdapter rows fallback entry side rel st0 blankStore A eg tg g4 cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  have _ := anyTable_length_eq U hdistinct
  intro schedule fallback entry rows distinct side rel RP env ownLaw L
  have hRP : RP = MsFinal.provider attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed :=
    providerWithAG_eq_provider attAdapter rows fallback entry side rel st0 blankStore A eg tg g4
      cost charges serialize exposed
      (anyReady_const U A hA)
      (anyEarlyGuard_const U eg heg)
      (anyTraceGuard_const U tg htg)
      (anyGuard4_const U g4 hg4)
  rw [hRP]
  exact multiOwn_rand_emptySim_bounded_of_env attAdapter rows fallback entry st0 blankStore cost charges
    serialize exposed env q k n p outside tailSeed C side rel distinct rfl
    (statementEnv_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    (statementEnv_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    hn1 hn hstore ownLaw hclass test

end ManySpend.MfFix
end
