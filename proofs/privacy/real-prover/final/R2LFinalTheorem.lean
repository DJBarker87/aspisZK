import R2LFinalProviderEq
import R2LPAllCampaign

/-!
# R2LFinalTheorem — Final Privacy Theorem for the Emitted Rust Prover

Combines:
1. `PTOP.R2L.Repair.emitted_quick_campaign_obs_eq_real_allSlots` (`R2LRepairJoinTarget.lean:755`),
2. `PTOP.R2L.Final.quickProviderAllSlots_fixed_eq` (`R2LFinalProviderEq.lean`), and
3. `ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots` (`R2LPAllCampaign.lean:288`),

to prove `PTOP.R2L.Final.privacy_many_payments_emitted_rust`: for every campaign `C` in
`ManySpend.CampOwn.Class C q k n p` (`1 ≤ n ≤ 2^20`, `st0.nonces.length ≤ 2^80`) and every
distinguisher `test`, the statistical distance between the **emitted Rust campaign observation**
(`emittedQuickCampaignObs`, running `prover.prove_masked_retrying_from_timed_with_digest` with
`nonDegenerateCheckInst` and wire serializer `payloadSerializer compactProofVecOfPublication`)
and the simulated side (`RPq` with fixed `realModelEarlyGuard`, `realModelTraceGuard`,
`realModelGuard4`, `realModelNonDegenerateCheck`) is at most `((q + k + n + p : Nat) : ℚ) / 2^100`.

Zero `hatt`, zero `QuickSufficient`, zero opaque row bundles (`GuardLibraryRows2` unpacked and
deduplicated). Every hypothesis is explicit by name.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.Final

open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2
open ManySpend.Own3 ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.MsFinal.randCampaignLaw ManySpend.MsFinal.relSpecOfProto
  ManySpend.Join2.statementEnv compactProofVecOfPublication

private abbrev Wire := ManySpend.AttSampler.Wire

/-- **Final Privacy Theorem for the Emitted Rust Prover (`pin3` `141b8f6681f`)**:
For every compiled payment list `U` (`c0 ∈ U`, distinct public inputs, `CompileReturn32` on
each listed payment, fixed real model guards `realModelEarlyGuard`, `realModelTraceGuard`,
`realModelGuard4` combined with `realModelNonDegenerateCheck`, wire serializer
`payloadSerializer compactProofVecOfPublication`, wallet law `KeysProduct55`, nonce-store
agreement `hres_agree`, finite host allocation, platform `PlatformWord64`, and the explicit
non-redundant Rust stdlib / `zeroize` rows of `emitted_quick_campaign_obs_eq_real_allSlots`),
for every campaign `C` of class `ManySpend.CampOwn.Class C q k n p` (`1 ≤ n ≤ 2^20`,
`st0.nonces.length ≤ 2^80`) and every distinguisher `test`, the statistical distance between
the emitted Rust campaign observation `emittedQuickCampaignObs` and the simulated side is at
most `((q + k + n + p : Nat) : ℚ) / 2^100`. -/
theorem privacy_many_payments_emitted_rust
    -- Payment universe & distinct public data
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    -- Platform (1)
    (platform : I1.PlatformWord64)
    -- Adopted Rust stdlib rows (11)
    (mapRow : I3.StdArrayMapPointwise19)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    -- New monomorphic Rust stdlib & `zeroize` rows (16 + wrap32/wrap64)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    -- Wallet nonce-store agreement
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    -- Finite host allocation success & model allocation totality
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    -- Per-payment compilation & fixed real-model guards / availability
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    -- Wallet coin law (`KeysProduct55`)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    -- Campaign, environment, bounds, and distinguisher
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform
      (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      mu nu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
      walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d)))
      (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  intro U' c0' h0' schedule fallback entry rows distinct serialize side rel RPq env ownLaw L
  have hA' : ∀ c' ∈ U', ∀ t, (c'.effects.data t).available = A t := by
    intro c' hc' t
    rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
    exact hA c hc t
  have hreturned' : ∀ c' ∈ U', I3.CompileReturn32 c'.payment c'.compiled :=
    returned_withCombinedGuard4 U realModelNonDegenerateCheck returned
  have htg' : ∀ c' ∈ U', c'.effects.traceGuard = realModelTraceGuard := by
    intro c' hc'
    rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
    exact htg c hc
  have haw' : ∀ c' ∈ U', ∀ m k, c'.effects.allocateWeights m k = true :=
    weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total
  have hae' : ∀ c' ∈ U', ∀ q', c'.effects.allocateEvaluation q' = true :=
    evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total
  have hobs :
      (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d)) =
      (fun d => test (pobservation (pexecution RPq env .real () C d))) := by
    funext d
    have hjoin := emitted_quick_campaign_obs_eq_real_allSlots
      U' fallback entry side rel st0 blankStore A hA' realModelEarlyGuard realModelTraceGuard
      cost charges exposed stStore platform
      mapRow (contents_exact_of_tryReserve tryReserveContents)
      reserve72 hco htz hrange hpair
      sortTotal sortAdopted dedupTotal dedupAdopted
      intoIter mt1 mt2 mt3 zRow (hrev_of_revBits revBits) htry_arr
      hmap hclone hopt64 hunwrap
      (mkGuardLibraryRows2 platform tryReserveContents hmap sortAdopted dedupAdopted optBranch revBits)
      hmapQ (hRevSpec_of_revBits revBits)
      wrap32 wrap64 row32 row64 hasref32 hres_agree
      hAlloc57 halloc havail8 hreturned' htg' haw' hae' failure env C d
    have hprov := quickProviderAllSlots_pobservation_real_eq rows fallback entry side rel
      st0 blankStore A cost charges exposed env C d
    exact congrArg test (hjoin.trans hprov)
  rw [hobs]
  exact ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots
    U c0 h0 hdistinct platform (i2_tryReserveContents_of_c tryReserveContents) htz
    returned weights_total evaluation_total A hA heg htg hg4
    mu nu hmu hnu walletKeys st0 ownWallet ownEffects cost charges serialize exposed
    D q k n p hn1 hn hstore outside tailSeed C hclass test

#print axioms privacy_many_payments_emitted_rust

end PTOP.R2L.Final
end
