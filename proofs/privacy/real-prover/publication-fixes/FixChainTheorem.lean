import FixChainUnrounded
import R2LFinalTheorem
import R2LFinalSat

/-!
# FixChainTheorem — Post-Processed Emitted Rust Privacy Theorems (Audit 28 HIGH-2)

Combines:
1. `FixChainPost` (Part 1: generic post-processing reduction for any public-only `f(public, wire, H)`
   making at most `Qf` oracle queries),
2. `FixChainArith` (Part 2: exact rational bound showing `unroundedAllSlotsBound (q + n * Qf) k n p L ≤
   ((q + k + n + p : Nat) : ℚ) / 2^100` for every `Qf ≤ 28430896`, `1 ≤ n ≤ 2^20`, `L ≤ 2^80`,
   including `Qf = 136` for `one_tx::pack` and `Qf = 1247` for `one_tx::pack` + `one_tx::verify_unobserved`),
3. `FixChainUnrounded` (unrounded all-slots bound of `privacy_many_payments_quick_real_allSlots`), and
4. `R2LFinalProviderEq` / `R2LRepairJoinTarget` (emitted Rust core retry alignment),

to prove:
- `PTOP.R2L.FixChain.privacy_many_payments_emitted_rust_unrounded` (exact unrounded bound),
- `PTOP.R2L.FixChain.privacy_many_payments_emitted_rust_post` (generic `Qf ≤ 28430896`, headline `((q+k+n+p):ℚ)/2^100`),
- `PTOP.R2L.FixChain.privacy_many_payments_emitted_rust_pack` (`Qf = 136`, `one_tx::pack` + 688-byte prefix),
- `PTOP.R2L.FixChain.privacy_many_payments_emitted_rust_pack_verify` (`Qf = 1247`, `one_tx::pack` + `one_tx::verify_unobserved` + 688-byte prefix),
- `PTOP.R2L.FixChain.privacy_two_exhibited_payments_emitted_rust_pack` (jointly inhabited on the two exhibited real payments + `modelNonceStore`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.FixChain

open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Inhab3 PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Final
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

/-! ## Direct Post-Processed Emitted-Rust Campaign Observation -/

/-- Direct post-processed observation when the emitted Rust core retry entry
`prover.prove_masked_retrying_from_timed_with_digest` (with `nonDegenerateCheckInst`) produces
each 57,607-byte `Wire`, and a public-only post-processor `f(r.publicInput, wire, d.oracle)`
(such as `one_tx::pack` + 688-byte afterstate prefix) transforms it into `Reply PubOut` before
delivery to `C'`. Neither the raw `Wire` nor `f`'s internal oracle queries are given to `C'`. -/
def postEmittedQuickCampaignObs {PubOut : Type}
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (st0 : WalletStore)
    (stStore : StateOnlyMaskNonceStore Store)
    (A : Nat → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (f : AspisRR.Public → Wire → Program Bytes State (Reply PubOut))
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire PubOut Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire PubOut Bytes State Unit) :=
  let rows := compiledRows (anyTable U')
  campaignLoopPost
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun _ _ _ x H sc store =>
      let idx := Multi.lookup rows fallback x
      emittedRetryReplyAndStore stStore Asm3.nonDegenerateCheckInst
        (compiledPubOf U' idx) (compiledOfTable U' idx)
        (fun k : Fin 8 => A k.val) failure x H sc.realCoins store)
    (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    f env d C' () st0.nonces 0 0 0

theorem postEmittedQuickCampaignObs_eq_projectObs {PubOut : Type}
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (st0 : WalletStore)
    (stStore : StateOnlyMaskNonceStore Store)
    (A : Nat → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (f : AspisRR.Public → Wire → Program Bytes State (Reply PubOut)) (Qf : Nat)
    (hf : ∀ x w H, ManySpend.FiniteTree.queries H (f x w) ≤ Qf)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire PubOut Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    postEmittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env f C' d =
    projectObs (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) f Qf ()
      (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env
        (compilePost (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) env.contextStep f Qf C' ()) d) :=
  campaignLoopPost_eq_projectObs _ _ _ _ _ f Qf hf env d C' () st0.nonces 0 0 0

/-! ## Unrounded Emitted-Rust Many-Payments Privacy Theorem -/

/-- Exact unrounded privacy theorem for the emitted Rust core retry prover:
identical hypotheses to `PTOP.R2L.Final.privacy_many_payments_emitted_rust` (without
requiring `hn1`, `hn`, or `hstore`), concluding the exact unrounded rational bound
`unroundedAllSlotsBound q k n p st0.nonces.length`. -/
theorem privacy_many_payments_emitted_rust_unrounded
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (platform : I1.PlatformWord64)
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
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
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
      unroundedAllSlotsBound q k n p st0.nonces.length := by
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
  exact privacy_many_payments_quick_real_allSlots_unrounded
    U c0 h0 hdistinct platform (i2_tryReserveContents_of_c tryReserveContents) htz
    returned weights_total evaluation_total A hA heg htg hg4
    mu nu hmu hnu walletKeys st0 ownWallet ownEffects cost charges serialize exposed
    D q k n p outside tailSeed C hclass test

/-! ## Post-Processed Emitted-Rust Privacy Theorems (Combining Parts 1 and 2) -/

/-- **Post-Processed Emitted-Rust Privacy Theorem (`Qf ≤ 28430896`)**:
For any public-only post-processor `f(public data, wire, H)` making at most `Qf ≤ 28430896`
oracle queries (`hf : ∀ x w H, queries H (f x w) ≤ Qf`), for every post-processed campaign
`C'` of class `CBoundedPost C' q k n p` (`1 ≤ n ≤ 2^20`, `st0.nonces.length ≤ 2^80`) and
every distinguisher `testPost`, the statistical distance between the post-processed emitted-Rust
observation `postEmittedQuickCampaignObs` and the post-processed simulated observation
`postPExecutionObs RPq env ... .simulated` is STILL at most `((q + k + n + p : Nat) : ℚ) / 2^100`. -/
theorem privacy_many_payments_emitted_rust_post {PubOut : Type}
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (platform : I1.PlatformWord64)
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
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p Qf : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80) (hQf : Qf ≤ 28430896)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (f : AspisRR.Public → Wire → Program Bytes State (Reply PubOut))
    (hf : ∀ x w H, ManySpend.FiniteTree.queries H (f x w) ≤ Qf)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire PubOut Bytes State Unit)
    (hclass : CBoundedPost C' q k n p)
    (testPost : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire PubOut Bytes State Unit) → Prop) :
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
    let C := compilePost (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) env.contextStep f Qf C' ()
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => testPost (postEmittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env f C' d)))
      (L.mass (fun d => testPost (postPExecutionObs RPq env (fun _ r => r.publicInput) f .simulated () C' d))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  intro U' c0' h0' schedule fallback entry rows distinct serialize side rel RPq env ownLaw C L
  have hCcls : ManySpend.CampOwn.Class C (q + n * Qf) k n p :=
    compilePost_cbounded (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) env.contextStep f Qf C' () q k n p hclass
  have hR :
      (fun d => testPost (postEmittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env f C' d)) =
      (fun d => testPost (projectObs (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) f Qf ()
        (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d))) := by
    funext d
    exact congrArg testPost (postEmittedQuickCampaignObs_eq_projectObs U' fallback entry rel st0 stStore A failure env f Qf hf C' d)
  have hS :
      (fun d => testPost (postPExecutionObs RPq env (fun _ r => r.publicInput) f .simulated () C' d)) =
      (fun d => testPost (projectObs (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) f Qf ()
        (pobservation (pexecution RPq env .simulated () C d)))) := by
    funext d
    exact congrArg testPost (postPExecutionObs_eq_projectObs RPq env (fun _ r => r.publicInput) f Qf hf .simulated () C' d)
  rw [hR, hS]
  have hunr := privacy_many_payments_emitted_rust_unrounded
    U c0 h0 hdistinct platform mapRow reserve72
    hco htz hrange hpair sortAdopted dedupAdopted optBranch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    stStore hres_agree hAlloc57 halloc havail8 weights_total evaluation_total returned
    A hA heg htg hg4 mu nu hmu hnu walletKeys st0 ownWallet ownEffects cost charges exposed
    D (q + n * Qf) k n p outside tailSeed failure C hCcls
    (fun obs => testPost (projectObs (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) f Qf () obs))
  exact hunr.trans (arithmetic_allSlots_post q k n p st0.nonces.length Qf hn1 hn hstore hQf)

/-- **Emitted-Rust Privacy Theorem for `one_tx::pack` + 688-byte Afterstate Prefix (`Qf = 136`)**:
Specializes `privacy_many_payments_emitted_rust_post` to `Qf = packQueries = 136` (matching
`one_tx::pack` at `141b8f6681f`: 115 digests in `prepare_packed` + 21 in `final_sumcheck_rounds`
+ 0 in `pack_nodes` and `frame_for_publication`). Retains the exact `((q + k + n + p : Nat) : ℚ) / 2^100`
headline for `1 ≤ n ≤ 2^20`, `st0.nonces.length ≤ 2^80`. -/
theorem privacy_many_payments_emitted_rust_pack {PubOut : Type}
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (platform : I1.PlatformWord64)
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
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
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
    (f : AspisRR.Public → Wire → Program Bytes State (Reply PubOut))
    (hf : ∀ x w H, ManySpend.FiniteTree.queries H (f x w) ≤ packQueries)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire PubOut Bytes State Unit)
    (hclass : CBoundedPost C' q k n p)
    (testPost : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire PubOut Bytes State Unit) → Prop) :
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
    let C := compilePost (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) env.contextStep f packQueries C' ()
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => testPost (postEmittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env f C' d)))
      (L.mass (fun d => testPost (postPExecutionObs RPq env (fun _ r => r.publicInput) f .simulated () C' d))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  privacy_many_payments_emitted_rust_post
    U c0 h0 hdistinct platform mapRow reserve72
    hco htz hrange hpair sortAdopted dedupAdopted optBranch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    stStore hres_agree hAlloc57 halloc havail8 weights_total evaluation_total returned
    A hA heg htg hg4 mu nu hmu hnu walletKeys st0 ownWallet ownEffects cost charges exposed
    D q k n p packQueries hn1 hn hstore (by decide) outside tailSeed failure f hf C' hclass testPost

/-- **Emitted-Rust Privacy Theorem for `one_tx::pack` + `one_tx::verify_unobserved` + 688-byte Prefix (`Qf = 1247`)**:
Same exact `((q + k + n + p : Nat) : ℚ) / 2^100` headline even when charging all 1,247 raw
queries of `one_tx::pack` (136) plus `one_tx::verify_unobserved` (1,111) in `finish_publication`. -/
theorem privacy_many_payments_emitted_rust_pack_verify {PubOut : Type}
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (platform : I1.PlatformWord64)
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
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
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
    (f : AspisRR.Public → Wire → Program Bytes State (Reply PubOut))
    (hf : ∀ x w H, ManySpend.FiniteTree.queries H (f x w) ≤ packAndVerifyQueries)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire PubOut Bytes State Unit)
    (hclass : CBoundedPost C' q k n p)
    (testPost : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire PubOut Bytes State Unit) → Prop) :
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
    let C := compilePost (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) env.contextStep f packAndVerifyQueries C' ()
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => testPost (postEmittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env f C' d)))
      (L.mass (fun d => testPost (postPExecutionObs RPq env (fun _ r => r.publicInput) f .simulated () C' d))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  privacy_many_payments_emitted_rust_post
    U c0 h0 hdistinct platform mapRow reserve72
    hco htz hrange hpair sortAdopted dedupAdopted optBranch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    stStore hres_agree hAlloc57 halloc havail8 weights_total evaluation_total returned
    A hA heg htg hg4 mu nu hmu hnu walletKeys st0 ownWallet ownEffects cost charges exposed
    D q k n p packAndVerifyQueries hn1 hn hstore (by decide) outside tailSeed failure f hf C' hclass testPost

/-! ## Two-Exhibited-Payments Instantiation for `Qf = 136` -/

/-- Jointly inhabited instantiation of `privacy_many_payments_emitted_rust_pack` (`Qf = 136`)
on the two exhibited real payments `[allSlotsSatWithdrawal, allSlotsSatTransfer]` + `modelNonceStore`. -/
theorem privacy_two_exhibited_payments_emitted_rust_pack {PubOut : Type}
    (std : StdRows3)
    (mapRow : I3.StdArrayMapPointwise19)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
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
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (st0 ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((allSlotsSatRows std e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (f : AspisRR.Public → Wire → Program Bytes State (Reply PubOut))
    (hf : ∀ x w H, ManySpend.FiniteTree.queries H (f x w) ≤ packQueries)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire PubOut Bytes State Unit)
    (hclass : CBoundedPost C' q k n p)
    (testPost : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire PubOut Bytes State Unit) → Prop) :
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
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      std.platformW (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore
      (fun _ _ => true)
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let C := compilePost (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) env.contextStep f packQueries C' ()
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => testPost (postEmittedQuickCampaignObs U' fallback entry rel st0 modelNonceStore
        (fun _ _ => true) failure env f C' d)))
      (L.mass (fun d => testPost (postPExecutionObs RPq env (fun _ r => r.publicInput) f .simulated () C' d))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  privacy_many_payments_emitted_rust_pack
    (allSlotsSatRows std e1 e2)
    (allSlotsSatWithdrawal std e1)
    (allSlotsSatRows_h0 std e1 e2)
    (allSlotsSatRows_hdistinct std e1 e2)
    std.platformW mapRow reserve72
    hco htz hrange hpair sortAdopted dedupAdopted std.branch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    modelNonceStore modelNonceStore_res_agree
    hAlloc57 halloc havail8
    (allSlotsSatRows_weights_total std e1 e2)
    (allSlotsSatRows_evaluation_total std e1 e2)
    (allSlotsSatRows_returned std e1 e2)
    (fun _ _ => true)
    (allSlotsSatRows_hA std e1 e2)
    (allSlotsSatRows_heg std e1 e2)
    (allSlotsSatRows_htg std e1 e2)
    (allSlotsSatRows_hg4 std e1 e2)
    PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
    (allSlotsSatRows_hmu std e1 e2)
    (allSlotsSatRows_hnu std e1 e2)
    allSlotsSatRows_walletKeys
    st0 ownWallet ownEffects cost charges exposed D q k n p hn1 hn hstore
    outside tailSeed failure f hf C' hclass testPost

#print axioms privacy_many_payments_emitted_rust_unrounded
#print axioms privacy_many_payments_emitted_rust_post
#print axioms privacy_many_payments_emitted_rust_pack
#print axioms privacy_many_payments_emitted_rust_pack_verify
#print axioms privacy_two_exhibited_payments_emitted_rust_pack

end PTOP.R2L.FixChain
end
