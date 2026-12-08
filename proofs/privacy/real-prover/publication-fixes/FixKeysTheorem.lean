import FixKeysPrivacyBridge
import FixClosureTheorem

/-!
# FixKeysTheorem — Emitted-Rust Privacy Theorem with Real `upload.rs` `create_with_seed` Nonce Keys

Closes Audit 28 MED-2 on top of `FixClosureTheorem` (HIGH-4 & HIGH-5 fixed):
replaces the assumed oracle-independent `KeysProduct55` nonce-key law with the actual real-wallet
key derivation of `crates/aspis-wallet/src/upload.rs:46-77`:
- draws `8` uniform 192-bit URL-safe seeds per call (`Seed32 := Fin 32 → Fin 64`),
- derives `key_{c, i} := H (cwsAddr (base c) (seeds c i) (program c))` in the shared random oracle,
- rejects any call with two equal keys (`¬ keysDistinct pc`) as a secret-independent refusal
  (`reply = none`, store unchanged, 0 prover calls).

Proves:
1. `emitted_rust_upload_keys_hop_bound`: replacing real `upload.rs` keys + duplicate-key refusal by
   independent uniform 256-bit keys (`walletMu`/`walletNu`) changes any campaign's outcome
   probability by at most `uploadKeysExtra (phase q k n p) n` (`≤ (q + k + n + p) / 2^142`).
2. `privacy_many_payments_emitted_rust_upload_keys`: applying the game-hop to the emitted Rust
   prover with real `upload.rs` keys + duplicate-key refusal STILL satisfies the exact headline
   bound `((q + k + n + p : Nat) : ℚ) / 2^100` (`0 sorry`, `0` new axioms, NO `KeysProduct55`
   assumption on `upload.rs`, NO `domain_new` assumption).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.FixKeys

open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Final
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2
open ManySpend.Own3 ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.AdaptivePublic ManySpend.PublicProvider ManySpend.FiniteLaw
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.MsFinal.relSpecOfProto
  ManySpend.Join2.statementEnv compactProofVecOfPublication

private theorem law_mass_push {T Z : Type} (L : Law T) (f : T → Z) (event : Z → Prop) :
    (push L f).mass event = L.mass (fun t => event (f t)) := by
  simp only [Law.mass, push, List.map_map, Function.comp_def]

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Emitted Prover Call & Campaign Observation with `upload.rs:64-66` Duplicate-Key Refusal -/

/-- Single-call emitted Rust prover wrapped with `crates/aspis-wallet/src/upload.rs:64-66`'s
intra-call duplicate-key check (`if keys[..i].contains(&keys[i]) { return Err(Error::Failed); }`).
On duplicate keys, the call refuses immediately (`none`, store unchanged, 0 prover queries)
independently of all payment secrets. -/
def emittedRetryReplyAndStoreUpload
    (stStore : StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store) :
    Reply Wire × Store :=
  if keysDistinct pc then
    emittedRetryReplyAndStore stStore chk pub compiled available failure x H pc store
  else
    (none, store)

/-- Top-level emitted Rust campaign observation WITH `upload.rs:64-66`'s intra-call duplicate-key
rejection before each honest call. -/
def emittedQuickCampaignObsUpload
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (st0 : WalletStore)
    (stStore : StateOnlyMaskNonceStore Store)
    (A : Nat → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) :=
  let rows := compiledRows (anyTable U')
  campaignLoopGen
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun _ _ _ x H sc store =>
      let idx := Multi.lookup rows fallback x
      emittedRetryReplyAndStoreUpload stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
        (compiledPubOf U' idx) (compiledOfTable U' idx)
        (fun k : Fin 8 => A k.val) failure x H sc.realCoins store)
    env d C () st0.nonces 0 0 0

/-- Real `upload.rs` random-oracle campaign law:
1. Samples `8 * n` uniform 192-bit URL-safe seeds (`Seed32`),
2. Samples the shared random oracle `H` uniformly on `D ∪ cwsSet base program seeds`,
3. Derives `keys c i := H (cwsAddr (base c) (seeds c i) (program c))`,
4. Samples independent uniform OS-RNG non-nonce coins (`root`, `saltSeed`) and `ownCoins ← ownLaw`. -/
def uploadCampaignLaw
    {F' E' : Type} [Field F'] [Field E'] [Fintype F'] [Fintype E']
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F' E')
    (D : Finset Bytes) (n p : Nat)
    (outside : Bytes → State) (tailSeed : Multi.TableSeed P)
    (base program : Fin n → State)
    (ownLaw : Law (Fin p → PC50)) :
    Law (Draw Unit Bytes State (Multi.TableSeed P)) :=
  push (uploadRealLaw D outside base program (randAuxLaw P n p ownLaw))
    (fun x => drawWithUpload P x.1 x.2.1 x.2.2.2 (Own3.restOf P outside tailSeed x.2.2.1))

private theorem dist_triangle_aux (a b c : ℚ) :
    distributionDistance a c ≤ distributionDistance a b + distributionDistance b c := by
  simp only [distributionDistance, max_le_iff]
  have h1 : a - b ≤ max (a - b) (b - a) := le_max_left _ _
  have h2 : b - a ≤ max (a - b) (b - a) := le_max_right _ _
  have h3 : b - c ≤ max (b - c) (c - b) := le_max_left _ _
  have h4 : c - b ≤ max (b - c) (c - b) := le_max_right _ _
  constructor <;> linarith

private theorem compiledRow_withCombinedGuard4_publicCheck_eq'
    (c1 : CompiledPayment)
    (w : ManySpend.Witness F) (x : AspisRR.Public) (hist : AspisRR.History) :
    let r := compiledRow (withCombinedGuard4 realModelNonDegenerateCheck c1)
    let P := AllPay.protocol c1.effects c1.payment c1.compiled
    (ManySpend.input Compile.maskPivot r.protocol.g r.protocol.base (protocolLayout r.protocol)
      r.protocol.words r.protocol.tower r.protocol.ext r.protocol.terminal
      r.protocol.domain r.protocol.queryPoint r.protocol.foldPoint
      realModelEarlyGuard r.protocol.traceGuard realModelGuard4
      r.aw r.ae w x hist).publicCheck =
    (ManySpend.input Compile.maskPivot P.g P.base (protocolLayout P)
      P.words P.tower P.ext P.terminal P.domain P.queryPoint P.foldPoint
      P.earlyGuard P.traceGuard realModelGuard4
      c1.effects.allocateWeights c1.effects.allocateEvaluation w x hist).publicCheck := by
  dsimp only [compiledRow, withCombinedGuard4, AllPay.protocol, AllPayModel.protocol,
    Compile.compiledSourceModel, CompileB.terminalModel, Compile.sourceInputs,
    ManySpend.input, PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
  rfl

/-! ## 2. Game-Hop Applied to Emitted Rust Prover -/

/-- **ROM Game-Hop on the Emitted Rust Prover**:
Replacing `upload.rs:46-77` nonce keys (`key_{c, i} := H (cwsAddr (base c) (seeds c i) (program c))`)
+ duplicate-key refusal (`emittedQuickCampaignObsUpload`) by independent uniform 256-bit keys
(`walletMu`/`walletNu`, `emittedQuickCampaignObs`) changes any campaign's outcome probability by at
most `uploadKeysExtra (ManySpend.CampOwn.phase q k n p) n`. -/
theorem emitted_rust_upload_keys_hop_bound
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
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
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
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedQuickCampaignObsUpload U' fallback entry rel st0 stStore A failure env C d)))
      (L_ideal.mass (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d))) ≤
      uploadKeysExtra (ManySpend.CampOwn.phase q k n p : ℚ) n := by
  intro U' c0' h0' schedule fallback entry rows distinct serialize side rel env ownLaw Dbig L_upload L_ideal
  let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore A
    realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
  have hA' : ∀ c' ∈ U', ∀ t, (c'.effects.data t).available = A t := by
    intro c' hc' t; rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact hA c hc t
  have hreturned' : ∀ c' ∈ U', I3.CompileReturn32 c'.payment c'.compiled :=
    returned_withCombinedGuard4 U realModelNonDegenerateCheck returned
  have htg' : ∀ c' ∈ U', c'.effects.traceGuard = realModelTraceGuard := by
    intro c' hc'; rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact htg c hc
  have haw' : ∀ c' ∈ U', ∀ m k, c'.effects.allocateWeights m k = true :=
    weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total
  have hae' : ∀ c' ∈ U', ∀ q', c'.effects.allocateEvaluation q' = true :=
    evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total
  have hallocGlue : PTOP.R2L.Glue.Stage4AllocSuccess :=
    halloc.toGlue platform (hrev_of_revBits revBits) (contents_exact_of_tryReserve tryReserveContents)
  have hobs_eq : ∀ d,
      emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d =
      pobservation (pexecution RPq env .real () C d) := by
    intro d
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
      hAlloc57 hallocGlue havail8 hreturned' htg' haw' hae' failure env C d
    have hprov := quickProviderAllSlots_pobservation_real_eq rows fallback entry side rel
      st0 blankStore A cost charges exposed env C d
    exact hjoin.trans hprov
  -- Apply `rom_upload_keys_game_hop_total` to `F_real`, `F_ideal`, `Q`
  let mkDraw : (Bytes → State) → (Fin n → Fin 8 → State) →
      ((Fin p → PC50) × (Fin n → Multi.TableSeed (WireMulti.protocols rows))) →
      Draw Unit Bytes State (WireMulti.Seed rows) :=
    fun H K aux => drawWithUpload (WireMulti.protocols rows) H K aux.2
      (Own3.restOf (WireMulti.protocols rows) outside tailSeed aux.1)
  let F_real := fun H K aux =>
    emittedQuickCampaignObsUpload U' fallback entry rel st0 stStore A failure env C (mkDraw H K aux)
  let F_ideal := fun H K aux =>
    emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C (mkDraw H K aux)
  let Q := fun H K aux =>
    logReads (HonestCall.execution RPq.base env .real () C (mkDraw H K aux)).2
  have hdup : ∀ H K aux, (∀ c : Fin n, Function.Injective (K c)) →
      F_real H K aux = F_ideal H K aux := by
    intro H K aux hinj
    dsimp only [F_real, F_ideal, emittedQuickCampaignObsUpload, emittedQuickCampaignObs]
    refine campaignLoopGen_congr_callFn _ _ _ _ _ env (mkDraw H K aux) C q k n p hclass () st0.nonces 0 0 0 ?_
    intro i _ _ x' store' _ hi2
    have hlt : i < n := by omega
    have hdk : keysDistinct ((mkDraw H K aux).samplerCoins i).realCoins := by
      change keysDistinct (MultiCampaign.seedAt (WireMulti.protocols rows) tailSeed
        (fun c => setSeedRealNonces (aux.2 c) (K c)) i).realCoins
      simp only [MultiCampaign.seedAt, hlt, ↓reduceDIte, setSeedRealNonces]
      exact hinj ⟨i, hlt⟩
    change emittedRetryReplyAndStoreUpload stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
        (compiledPubOf U' (Multi.lookup rows fallback x'))
        (compiledOfTable U' (Multi.lookup rows fallback x'))
        (fun k : Fin 8 => A k.val) failure x' (mkDraw H K aux).oracle
        ((mkDraw H K aux).samplerCoins i).realCoins store' =
      emittedRetryReplyAndStore stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
        (compiledPubOf U' (Multi.lookup rows fallback x'))
        (compiledOfTable U' (Multi.lookup rows fallback x'))
        (fun k : Fin 8 => A k.val) failure x' (mkDraw H K aux).oracle
        ((mkDraw H K aux).samplerCoins i).realCoins store'
    simp only [emittedRetryReplyAndStoreUpload, hdk, ↓reduceIte]
  have htrace : ∀ H₁ H₂ K aux, (∀ q' ∈ Q H₁ K aux, H₁ q' = H₂ q') →
      F_ideal H₁ K aux = F_ideal H₂ K aux := by
    intro H₁ H₂ K aux hagree
    change emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C (mkDraw H₁ K aux) =
      emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C (mkDraw H₂ K aux)
    rw [hobs_eq (mkDraw H₁ K aux), hobs_eq (mkDraw H₂ K aux)]
    have hdraw_eq : mkDraw H₂ K aux = { mkDraw H₁ K aux with oracle := H₂ } := rfl
    rw [hdraw_eq]
    exact pexecution_real_congr_oracle RPq env () C (mkDraw H₁ K aux) H₂ hagree
  have hbudget : ∀ H K aux, (Q H K aux).length ≤ ManySpend.CampOwn.phase q k n p := by
    intro H K aux
    have htg_rows : ∀ j : Fin schedule.length, (rows j).protocol.traceGuard = realModelTraceGuard :=
      anyTraceGuard_const U' realModelTraceGuard htg'
    have hq_eq := quickProviderAllSlots_real_reads_le_phase rows fallback entry side rel st0 blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
      env
      (statementEnv_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
        ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
      (statementEnv_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
        ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
      q k n p C hclass (mkDraw H K aux)
    have hEqRP : RPq = { providerWithAG attAdapter rows fallback entry side rel st0 blankStore A
        realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
        cost charges serialize exposed with
      base := { (providerWithAG attAdapter rows fallback entry side rel st0 blankStore A
        realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
        cost charges serialize exposed).base with
        code := fun i c r x w pc st seed =>
          let j := Multi.lookup rows fallback x
          let row := rows j
          let P := row.protocol
          quickNativeCodeAllSlots Compile.maskPivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck P.domain
            row.aw row.ae serialize i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } } := by
      dsimp only [RPq, ManySpend.Quick.AllSlots.quickProviderAllSlots]
      congr 1; congr 1
      funext i c r x w pc st seed
      rw [htg_rows (Multi.lookup rows fallback x)]
    change (logReads (HonestCall.execution RPq.base env .real () C (mkDraw H K aux)).2).length ≤ _
    rw [hEqRP]
    exact hq_eq
  have hL_upload :
      L_upload.mass (fun d => test (emittedQuickCampaignObsUpload U' fallback entry rel st0 stStore A failure env C d)) =
      (uploadRealLaw Dbig outside base program (randAuxLaw (WireMulti.protocols rows) n p ownLaw)).mass
        (fun x => test (F_real x.1 x.2.1 x.2.2)) :=
    law_mass_push _ _ _
  have hL_ideal :
      L_ideal.mass (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d)) =
      (uploadIdealLaw Dbig outside (randAuxLaw (WireMulti.protocols rows) n p ownLaw)).mass
        (fun x => test (F_ideal x.1 x.2.1 x.2.2)) := by
    have hEq := uploadIdealLaw_eq_randLaw (WireMulti.protocols rows) Dbig n p outside tailSeed ownLaw
      (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d))
    exact hEq.symm
  rw [hL_upload, hL_ideal]
  exact rom_upload_keys_game_hop_total Dbig outside base program
    (randAuxLaw (WireMulti.protocols rows) n p ownLaw) F_real F_ideal Q
    (ManySpend.CampOwn.phase q k n p) hdup htrace hbudget test

/-! ## 3. Headline Emitted-Rust Privacy Theorem with Real `upload.rs` Keys -/

/-- **Final Privacy Theorem for the Emitted Rust Prover with Real `upload.rs:46-77` Nonce Keys
(Audit 28 MED-2 + HIGH-4 + HIGH-5 fixed)**:
Replaces the assumed oracle-independent `KeysProduct55` nonce-key law with real `upload.rs`
`create_with_seed` key derivation (`key_{c,i} = H(base_c || seed_{c,i} || program_c)` for uniform
192-bit URL-safe seeds) and intra-call duplicate-key rejection (`emittedQuickCampaignObsUpload`).
The exact headline bound `((q + k + n + p : Nat) : ℚ) / 2^100` STANDS! -/
theorem privacy_many_payments_emitted_rust_upload_keys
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
    -- Finite host allocation success (pure try_reserve / allocation only, no domain_new)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    -- Per-payment compilation & fixed real-model guards / availability / uniform non-nonce OS RNG
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    -- Campaign, environment, bounds, `upload.rs` base/program keys, and distinguisher
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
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
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedQuickCampaignObsUpload U' fallback entry rel st0 stStore A failure env C d)))
      (L_ideal.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  intro U' c0' h0' schedule fallback entry rows distinct serialize side rel RPq env ownLaw Dbig L_upload L_ideal
  have hhop := emitted_rust_upload_keys_hop_bound U c0 h0 hdistinct
    platform mapRow reserve72 hco htz hrange hpair
    sortAdopted dedupAdopted optBranch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    stStore hres_agree hAlloc57 halloc havail8 weights_total evaluation_total returned A hA htg
    hmu hnu st0 ownWallet ownEffects cost charges exposed D q k n p outside tailSeed base program
    failure C hclass test
  have hA' : ∀ c' ∈ U', ∀ t, (c'.effects.data t).available = A t := by
    intro c' hc' t; rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact hA c hc t
  have heg' : ∀ c' ∈ U', c'.effects.earlyGuard = realModelEarlyGuard := by
    intro c' hc'; rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact heg c hc
  have htg' : ∀ c' ∈ U', c'.effects.traceGuard = realModelTraceGuard := by
    intro c' hc'; rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact htg c hc
  have hg4' : ∀ c' ∈ U', c'.effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch := by
    intro c' hc'
    rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
    show (fun ch => c.effects.guard4 ch && realModelNonDegenerateCheck ch) =
      fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch
    rw [hg4 c hc]
  have hreturned' : ∀ c' ∈ U', I3.CompileReturn32 c'.payment c'.compiled :=
    returned_withCombinedGuard4 U realModelNonDegenerateCheck returned
  have haw' : ∀ c' ∈ U', ∀ m k, c'.effects.allocateWeights m k = true :=
    weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total
  have hae' : ∀ c' ∈ U', ∀ q', c'.effects.allocateEvaluation q' = true :=
    evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total
  have hallocGlue : PTOP.R2L.Glue.Stage4AllocSuccess :=
    halloc.toGlue platform (hrev_of_revBits revBits) (contents_exact_of_tryReserve tryReserveContents)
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
      hAlloc57 hallocGlue havail8 hreturned' htg' haw' hae' failure env C d
    have hprov := quickProviderAllSlots_pobservation_real_eq rows fallback entry side rel
      st0 blankStore A cost charges exposed env C d
    exact congrArg test (hjoin.trans hprov)
  have hSuf : ∀ (i : Fin schedule.length) (w : ManySpend.Witness F) (x : AspisRR.Public)
      (hist : AspisRR.History) (ch : PublicChallenges7),
      (rows i).protocol.traceGuard ch = true →
      realModelGuard4 ch = true →
      realModelNonDegenerateCheck ch = true →
      (ManySpend.input Compile.maskPivot (rows i).protocol.g (rows i).protocol.base
        (protocolLayout (rows i).protocol) (rows i).protocol.words (rows i).protocol.tower
        (rows i).protocol.ext (rows i).protocol.terminal (rows i).protocol.domain
        (rows i).protocol.queryPoint (rows i).protocol.foldPoint
        realModelEarlyGuard (rows i).protocol.traceGuard realModelGuard4
        (rows i).aw (rows i).ae w x hist).publicCheck ch = true := by
    intro i w x hist ch htc hgc hndc
    obtain ⟨c1, hc1, hcj⟩ := List.mem_map.mp (anyTable_mem U' i)
    have htg_i : (rows i).protocol.traceGuard = realModelTraceGuard := by
      show schedule[i].effects.traceGuard = realModelTraceGuard
      rw [← hcj]; exact htg c1 hc1
    rw [htg_i] at htc
    have hs := quickSufficient_real_uncond U c1 hc1 w x hist ch htc hgc hndc
    have hEqP : (ManySpend.input Compile.maskPivot (rows i).protocol.g (rows i).protocol.base
        (protocolLayout (rows i).protocol) (rows i).protocol.words (rows i).protocol.tower
        (rows i).protocol.ext (rows i).protocol.terminal (rows i).protocol.domain
        (rows i).protocol.queryPoint (rows i).protocol.foldPoint
        realModelEarlyGuard (rows i).protocol.traceGuard realModelGuard4
        (rows i).aw (rows i).ae w x hist).publicCheck =
      (ManySpend.input Compile.maskPivot (AllPay.protocol c1.effects c1.payment c1.compiled).g
        (AllPay.protocol c1.effects c1.payment c1.compiled).base
        (protocolLayout (AllPay.protocol c1.effects c1.payment c1.compiled))
        (AllPay.protocol c1.effects c1.payment c1.compiled).words
        (AllPay.protocol c1.effects c1.payment c1.compiled).tower
        (AllPay.protocol c1.effects c1.payment c1.compiled).ext
        (AllPay.protocol c1.effects c1.payment c1.compiled).terminal
        (AllPay.protocol c1.effects c1.payment c1.compiled).domain
        (AllPay.protocol c1.effects c1.payment c1.compiled).queryPoint
        (AllPay.protocol c1.effects c1.payment c1.compiled).foldPoint
        (AllPay.protocol c1.effects c1.payment c1.compiled).earlyGuard
        (AllPay.protocol c1.effects c1.payment c1.compiled).traceGuard realModelGuard4
        c1.effects.allocateWeights c1.effects.allocateEvaluation w x hist).publicCheck := by
      change (ManySpend.input Compile.maskPivot (compiledRow schedule[i]).protocol.g
        (compiledRow schedule[i]).protocol.base (protocolLayout (compiledRow schedule[i]).protocol)
        (compiledRow schedule[i]).protocol.words (compiledRow schedule[i]).protocol.tower
        (compiledRow schedule[i]).protocol.ext (compiledRow schedule[i]).protocol.terminal
        (compiledRow schedule[i]).protocol.domain (compiledRow schedule[i]).protocol.queryPoint
        (compiledRow schedule[i]).protocol.foldPoint realModelEarlyGuard
        (compiledRow schedule[i]).protocol.traceGuard realModelGuard4
        (compiledRow schedule[i]).aw (compiledRow schedule[i]).ae w x hist).publicCheck = _
      rw [← hcj]
      exact compiledRow_withCombinedGuard4_publicCheck_eq' c1 w x hist
    rw [hEqP]
    exact hs
  have hunr := privacy_many_payments_quick_real_allSlots_core_unrounded rows fallback entry distinct side rel st0 A
    (anyReady_const U' A hA')
    (anyEarlyGuard_const U' realModelEarlyGuard heg')
    (anyTraceGuard_const U' realModelTraceGuard htg')
    (anyGuard4_const U' (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) hg4')
    hSuf cost charges serialize exposed env
    (statementEnv_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    (statementEnv_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    q k n p outside tailSeed C hclass ownLaw test
  have hunr' : distributionDistance
      (L_ideal.mass (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d)))
      (L_ideal.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K
        (st0.nonces.length + st0.nonces.length)
        (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
        ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
        (ManySpend.CampOwn.footprintT 1111 ManySpend.Capacity.providerReadCap p
          (ManySpend.CampOwn.budget ManySpend.Capacity.providerReadCap q k n p)) +
      (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := by
    rw [hobs]
    exact hunr
  have htri := dist_triangle_aux
    (L_upload.mass (fun d => test (emittedQuickCampaignObsUpload U' fallback entry rel st0 stStore A failure env C d)))
    (L_ideal.mass (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d)))
    (L_ideal.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d))))
  have harith := arithmetic_allSlots_with_uploadKeys q k n p st0.nonces.length hn1 hn hstore
  linarith

#print axioms emitted_rust_upload_keys_hop_bound
#print axioms privacy_many_payments_emitted_rust_upload_keys

end PTOP.R2L.FixKeys
end
