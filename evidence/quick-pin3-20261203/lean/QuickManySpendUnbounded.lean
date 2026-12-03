import QuickProvider
import MfFixUnbounded

/-! Unbounded-store many-payment privacy corollary for the quick model prover
(`NonDegenerateCheck`), transferred directly from `ManySpend.MfFix.privacy_many_payments_unbounded`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.Quick

open PTOP.Quick PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2 ManySpend.Own3
open ManySpend.MsFinal ManySpend.MfFix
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

theorem privacy_many_payments_quick_unbounded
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
    (eg : List Q4 → Bool) (tg g4 ndCheck : PublicChallenges7 → Bool)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = eg)
    (htg : ∀ c ∈ U, c.effects.traceGuard = tg)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = g4)
    (hsuf : QuickSufficient U tg g4 ndCheck)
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
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 ndCheck)))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 ndCheck)
    let c0' := withCombinedGuard4 ndCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform range reserve
      mapRow optionEq andT andW trailing
      (fun i => returned_withCombinedGuard4 U ndCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U ndCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U ndCheck evaluation_total _ (anyTable_mem U' i))
      mu nu
      (fun i => hmu_withCombinedGuard4 U ndCheck mu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U ndCheck nu hnu _ (anyTable_mem U' i))
      walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RPq := quickProvider rows fallback entry side rel st0 blankStore A eg tg g4 ndCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RPq env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 +
        96 * (n : ℚ) * (st0.nonces.length : ℚ) / 2^190 := by
  intro U' c0' h0' schedule fallback entry rows distinct side rel RPq env ownLaw L
  have hbase := ManySpend.MfFix.privacy_many_payments_unbounded U' c0' h0'
    (List.pairwise_map.mpr (hdistinct.imp fun h => h))
    platform range reserve mapRow optionEq andT andW trailing
    (returned_withCombinedGuard4 U ndCheck returned)
    (weights_withCombinedGuard4 U ndCheck weights_total)
    (evaluation_withCombinedGuard4 U ndCheck evaluation_total)
    A (fun c hc => by obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact hA c1 hc1)
    eg tg (fun ch => g4 ch && ndCheck ch)
    (fun c hc => by obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact heg c1 hc1)
    (fun c hc => by obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact htg c1 hc1)
    (fun c hc => by
      obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc
      show (fun ch => c1.effects.guard4 ch && ndCheck ch) = fun ch => g4 ch && ndCheck ch
      rw [hg4 c1 hc1])
    mu nu
    (hmu_withCombinedGuard4 U ndCheck mu hmu)
    (hnu_withCombinedGuard4 U ndCheck nu hnu)
    walletKeys st0 ownWallet ownEffects cost charges serialize exposed
    D q k n p hn1 hn outside tailSeed C hclass test
  let RPd := providerWithAG attAdapter rows fallback entry side rel st0 blankStore
    A eg tg (fun ch => g4 ch && ndCheck ch) cost charges serialize exposed
  have hreal : ∀ d,
      pobservation (pexecution RPq env .real () C d) =
      pobservation (pexecution RPd env .real () C d) :=
    fun d => quickProvider_pobservation_real_eq U c0 h0 tg g4 ndCheck htg hg4 hsuf
      side rel st0 blankStore A eg cost charges serialize exposed env C d
  have hsim : ∀ d,
      pobservation (pexecution RPq env .simulated () C d) =
      pobservation (pexecution RPd env .simulated () C d) :=
    fun d => quickProvider_pobservation_sim_eq rows fallback entry side rel st0 blankStore
      A eg tg g4 ndCheck cost charges serialize exposed env C d
  have hreal_m : L.mass (fun d => test (pobservation (pexecution RPq env .real () C d))) =
      L.mass (fun d => test (pobservation (pexecution RPd env .real () C d))) :=
    congrArg L.mass (funext fun d => congrArg test (hreal d))
  have hsim_m : L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d))) =
      L.mass (fun d => test (pobservation (pexecution RPd env .simulated () C d))) :=
    congrArg L.mass (funext fun d => congrArg test (hsim d))
  exact le_of_eq_of_le (congrArg₂ distributionDistance hreal_m hsim_m) hbase

#print axioms privacy_many_payments_quick_unbounded

end ManySpend.Quick
end
