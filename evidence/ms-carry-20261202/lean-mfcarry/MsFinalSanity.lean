import MsFinalFinal

/-! Sanity checks for `ManySpend.MsFinal.privacy_many_payments`:
1. `sanityCampaign`: a concrete adaptive campaign that makes TWO different honest
   payments (the second chosen adaptively from the first reply, which carries the
   attempt index), ONE own proof `(xOut, wOut)` OUTSIDE `U`, and ONE submission.
2. `sanityCampaign_in_class`: `sanityCampaign` is in `ManySpend.CampOwn.Class _ 0 1 2 1`.
3. `sanityCampaign_privacy`: `ManySpend.MsFinal.privacy_many_payments` applies directly
   to `sanityCampaign`, giving `distributionDistance ≤ 4 / 2^100`.
4. `sanity_two_different_honest_payments_allowed`: for any two payments `c₁, c₂ ∈ U`
   with distinct public inputs (`anyPub c₁ ≠ anyPub c₂`) passing `sourcePublicCheck`,
   both are honest-allowed under `providerWithA` and have distinct public inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MsFinal.Sanity

open PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2 ManySpend.Own3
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

/-- Concrete adaptive campaign:
1. Honest payment `req₁`;
2. Honest payment `choose₂ rep₁`, chosen adaptively from the 1st reply `rep₁`
   (e.g. inspecting whether `rep₁` succeeded and its attempt index);
3. Own proof `.prove xOut wOut` for a statement `xOut` outside `U`;
4. Submission `.submit (.done (pickSub rep₁ rep₂ repOwn))`. -/
def sanityCampaign
    (req₁ : ManySpend.Request)
    (choose₂ : Option (Reply Wire) → ManySpend.Request)
    (xOut : AspisRR.Public) (wOut : ManySpend.Witness F)
    (pickSub : Option (Reply Wire) → Option (Reply Wire) → Reply Wire → Wire) :
    HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit :=
  .call req₁ true fun rep₁ =>
    .call (choose₂ rep₁) true fun rep₂ =>
      .prove xOut wOut fun repOwn =>
        .submit (.done (pickSub rep₁ rep₂ repOwn)) fun v =>
          .stop v

/-- `sanityCampaign` belongs to `ManySpend.CampOwn.Class _ 0 1 2 1`
(`q = 0` direct reads, `k = 1` submission, `n = 2` honest payments, `p = 1` own proof). -/
theorem sanityCampaign_in_class
    (req₁ : ManySpend.Request)
    (choose₂ : Option (Reply Wire) → ManySpend.Request)
    (xOut : AspisRR.Public) (wOut : ManySpend.Witness F)
    (pickSub : Option (Reply Wire) → Option (Reply Wire) → Reply Wire → Wire) :
    ManySpend.CampOwn.Class (sanityCampaign req₁ choose₂ xOut wOut pickSub) 0 1 2 1 := by
  refine ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ =>
    ⟨by omega, 0, le_rfl, fun _ => le_rfl, fun _ => trivial⟩⟩⟩⟩

/-- `privacy_many_payments` applies directly to `sanityCampaign`, giving
`distributionDistance ≤ 4 / 2^100`. -/
theorem sanityCampaign_privacy
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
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
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable U)))
    (req₁ : ManySpend.Request)
    (choose₂ : Option (Reply Wire) → ManySpend.Request)
    (xOut : AspisRR.Public) (wOut : ManySpend.Witness F)
    (pickSub : Option (Reply Wire) → Option (Reply Wire) → Reply Wire → Wire)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let C := sanityCampaign req₁ choose₂ xOut wOut pickSub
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
    let RP := providerWithA attAdapter rows fallback entry side rel st0 blankStore A cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) 1
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env 2 1 outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      ((0 + 1 + 2 + 1 : Nat) : ℚ) / 2^100 :=
  privacy_many_payments U c0 h0 platform range reserve mapRow optionEq andT andW trailing returned
    weights_total evaluation_total A hA mu nu hmu hnu walletKeys st0 ownWallet ownEffects
    cost charges serialize exposed D 0 1 2 1 (by omega) (by omega) hstore outside tailSeed
    (sanityCampaign req₁ choose₂ xOut wOut pickSub)
    (sanityCampaign_in_class req₁ choose₂ xOut wOut pickSub) test

/-- Any two payments `c₁, c₂ ∈ U` with distinct well-formed public inputs yield two
distinct honest-allowed requests (which may be chosen adaptively by `sanityCampaign`). -/
theorem sanity_two_different_honest_payments_allowed
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (c₁ c₂ : CompiledPayment) (hc₁ : c₁ ∈ U) (hc₂ : c₂ ∈ U)
    (hne : anyPub c₁ ≠ anyPub c₂)
    (hwf₁ : sourcePublicCheck (anyPub c₁) = true)
    (hwf₂ : sourcePublicCheck (anyPub c₂) = true) :
    ∃ req₁ req₂ : ManySpend.Request,
      req₁.publicInput = anyPub c₁ ∧
      req₂.publicInput = anyPub c₂ ∧
      req₁.publicInput ≠ req₂.publicInput ∧
      ManySpend.Allowed (schedulePolicy (compiledRows (anyTable U)) (anyEntry U c0 h0)) req₁ ∧
      ManySpend.Allowed (schedulePolicy (compiledRows (anyTable U)) (anyEntry U c0 h0)) req₂ := by
  obtain ⟨i₁, hi₁⟩ := dedupBy_index anyPub U c₁ hc₁
  obtain ⟨i₂, hi₂⟩ := dedupBy_index anyPub U c₂ hc₂
  have he₁ : anyEntry U c0 h0 i₁.val = i₁ := entryOf_index _ _ i₁
  have he₂ : anyEntry U c0 h0 i₂.val = i₂ := entryOf_index _ _ i₂
  refine ⟨⟨i₁.val, anyPub c₁⟩, ⟨i₂.val, anyPub c₂⟩, rfl, rfl, hne, ?_, ?_⟩
  · show sourcePublicCheck (anyPub c₁) = true ∧
      anyPub c₁ = (compiledRows (anyTable U) (anyEntry U c0 h0 i₁.val)).publicInput
    rw [he₁]; exact ⟨hwf₁, hi₁.symm⟩
  · show sourcePublicCheck (anyPub c₂) = true ∧
      anyPub c₂ = (compiledRows (anyTable U) (anyEntry U c0 h0 i₂.val)).publicInput
    rw [he₂]; exact ⟨hwf₂, hi₂.symm⟩

end ManySpend.MsFinal.Sanity
end
