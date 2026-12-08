import PvFinalBridge
import FixKeysTheorem

/-!
# PvFinalTheorem — Unified Headline Privacy Theorem (`PvFinal.privacy_rust_page_final`)

Combines ALL FIVE Audit 28/29 repairs simultaneously into ONE theorem
`PvFinal.privacy_rust_page_final`, achieving the exact headline bound
`((q + k + n + p : Nat) : ℚ) / 2^100` from the unrounded bound:
- **(a) `fix-quick`**: `client-quick` emitted prover with its emitted `NonDegenerateCheck`
  (`prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck`).
- **(b) `fix-chain`**: Adaptive observer `C' : PostCampaign` sees ONLY the on-chain framed output
  `pubPostFn` = emitted `client-quick` `one_tx::pack` (`≤ 136`, PROVED in `PvFinalPackCore`) +
  `one_tx::verify_unobserved` (`≤ 1,390`, PROVED in `PvFinalPackVerify`) + `PROOF_BYTES` +
  688-byte `frame_for_publication` (`≤ 1,526`, PROVED directly on the emitted code — NO abstract
  `f`, NO assumed query bound).
- **(c) `fix-store`**: General nonce store `(S, s0, stStore, seen, ioOk)` satisfying
  `WalletStoreContract stStore seen ioOk` with `(seen s0).card ≤ 2^80` and arbitrary per-call
  liveness `callLive : Nat → Bool` (NO `hres_agree`), instantiated below for BOTH:
  - emitted `NonceLedger<FS>` under `LedgerE2Clauses` (`privacy_rust_page_final_nonceLedger`), and
  - `inMemoryPairKeyStore` / `InMemoryStateOnlyMaskNonceStore` with zero store assumptions
    (`privacy_rust_page_final_inMemoryStore`).
- **(d) `fix-keys`**: Real `upload.rs:46-77` wallet keys from `create_with_seed` in the shared
  random oracle (`uploadCampaignLaw`, `dupAbort = true`), eliminating BOTH `KeysProduct55` and
  `walletKeys` from the hypotheses.
- **(e) `fix-closure`**: Pure-allocation `PTOP.R2L.FixClosure.Stage4AllocSuccess` (`Vec.try_reserve_exact`
  only; `EncodingDomain.new` is proved, not assumed).

Also provides:
- `PvFinal.privacy_rust_page_final_all_live` (`ioOk = true`, `callLive = fun _ => true`, where the
  simulated side is literally `postPExecutionObs RPq env pubOf (pubPostFn ...) .simulated () C' d`),
- `PvFinal.privacy_rust_page_final_nonceLedger` (emitted `NonceLedger<FS>` under `LedgerE2Clauses`),
- `PvFinal.privacy_rust_page_final_inMemoryStore` (`inMemoryPairKeyStore`, zero store/FS clauses).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PvFinal

open scoped BigOperators
open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall HonestCall.Rev2 V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Own3
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Join2 ManySpend.AdaptivePublic
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Final
open PTOP.R2L.FixKeys PTOP.R2L.FixStore PTOP.R2L.FixQuick PTOP.R2L.FixChain
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.MsFinal.relSpecOfProto
  ManySpend.Join2.statementEnv compactProofVecOfPublication
  PTOP.R2L.FixStore.emittedQuickCampaignObsStore

private abbrev Wire := ManySpend.AttSampler.Wire

private theorem law_mass_push_pv {T Z : Type} (L : Law T) (f : T → Z) (event : Z → Prop) :
    (push L f).mass event = L.mass (fun t => event (f t)) := by
  simp only [Law.mass, push, List.map_map, Function.comp_def]

private theorem compiledRow_withCombinedGuard4_publicCheck_eq_pv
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

/-- **Unified Final Privacy Theorem for the Emitted Rust Prover (`pin3` `141b8f6681f`,
`client-quick` emission, ALL FIVE Audit 28/29 fixes combined)**:
- **(a) `fix-quick`**: emitted `client-quick` prover with emitted `NonDegenerateCheck`,
- **(b) `fix-chain`**: observer `C' : PostCampaign` sees `pubPostFn` = emitted `one_tx::pack`
  (`≤ 136`) + `one_tx::verify_unobserved` (`≤ 1,390`) + `PROOF_BYTES` + 688-byte
  `frame_for_publication` (`≤ 1,526`, PROVED directly on emitted code),
- **(c) `fix-store`**: ANY store `(S, s0, stStore, seen, ioOk)` meeting `WalletStoreContract`
  with `(seen s0).card ≤ 2^80` and per-call liveness `callLive` (NO `hres_agree`),
- **(d) `fix-keys`**: real `upload.rs` wallet keys from `create_with_seed` in the shared ROM
  (`uploadCampaignLaw`, `dupAbort = true`; NO `KeysProduct55`, NO `walletKeys`),
- **(e) `fix-closure`**: pure-allocation `PTOP.R2L.FixClosure.Stage4AllocSuccess` (NO `domain_new`),
- **Bound**: `≤ ((q + k + n + p : Nat) : ℚ) / 2^100`, proved from the exact unrounded bound
  `pvFinalUnroundedBound q k n p (seen s0).card pubFinishQueries`. -/
theorem privacy_rust_page_final
    -- Payment universe & distinct public data (payment)
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    -- Platform (platform)
    (platform : I1.PlatformWord64)
    -- Adopted Rust stdlib rows (library row)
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
    -- New monomorphic Rust stdlib & `zeroize` rows (library row)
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
    -- General wallet nonce store & contract (wallet file-system clause / store contract)
    (S : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (hseen0 : (seen s0).card ≤ 2^80)
    -- Finite host allocation success (allocation; pure try_reserve / allocation only, no domain_new)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    -- Per-payment compilation, guards, availability & uniform non-nonce OS RNG (payment)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    -- Campaign parameters: per-call liveness, failure schedule, own-prover, decoder, budgets, upload base/program, observer
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun k : Fin 8 => A k.val)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platform U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let effLive : Nat → Bool := fun i => callLive i && ioOk
    let C_live := skipDeadCalls effLive C 0
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_live side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_live side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 stStore avail failure true platform env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d)))))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  have _ := anyTable_length_eq (U.map (withCombinedGuard4 realModelNonDegenerateCheck))
    (List.pairwise_map.mpr (hdistinct.imp fun h => h))
  intro U' c0' h0' schedule fallback entry rows distinct serialize side rel env pubOf f C effLive C_live RPq ownLaw Dbig L_upload L_ideal
  -- 1. Payment-universe lifting & pure-allocation coercion (`FixClosure.Stage4AllocSuccess → Glue.Stage4AllocSuccess`)
  have hA' : ∀ c ∈ U', ∀ t, (c.effects.data t).available = A t := by
    intro c hc t; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact hA c1 hc1 t
  have heg' : ∀ c ∈ U', c.effects.earlyGuard = realModelEarlyGuard := by
    intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact heg c1 hc1
  have htg' : ∀ c ∈ U', c.effects.traceGuard = realModelTraceGuard := by
    intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact htg c1 hc1
  have hg4' : ∀ c ∈ U', c.effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch := by
    intro c hc
    obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc
    show (fun ch => c1.effects.guard4 ch && realModelNonDegenerateCheck ch) =
      fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch
    rw [hg4 c1 hc1]
  have hreturned' : ∀ c' ∈ U', I3.CompileReturn32 c'.payment c'.compiled :=
    returned_withCombinedGuard4 U realModelNonDegenerateCheck returned
  have haw' : ∀ c' ∈ U', ∀ m k', c'.effects.allocateWeights m k' = true :=
    weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total
  have hae' : ∀ c' ∈ U', ∀ q', c'.effects.allocateEvaluation q' = true :=
    evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total
  have hallocGlue : PTOP.R2L.Glue.Stage4AllocSuccess :=
    halloc.toGlue platform (hrev_of_revBits revBits) (contents_exact_of_tryReserve tryReserveContents)
  -- 2. Compiled & dead-call-compacted campaign query budgets (`q + n * 1526`)
  have hclass : ManySpend.CampOwn.Class C (q + n * pubFinishQueries) k n p :=
    compilePost_cbounded pubOf env.contextStep f pubFinishQueries C' () q k n p hclass'
  have hclass_live : ManySpend.CampOwn.Class C_live (q + n * pubFinishQueries) k n p :=
    skipDeadCalls_cbounded effLive C 0 (q + n * pubFinishQueries) k n p hclass
  -- 3. `RPq` matches `quickProviderAllSlots` form in `FixKeysPrivacyBridge`
  let baseRP := providerWithAG attAdapter rows fallback entry side rel blankStore blankStore A
    realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    cost charges serialize exposed
  let RPq' := { baseRP with
    base := { baseRP.base with
      code := fun i c r x w pc st seed =>
        let j := Multi.lookup rows fallback x
        let row := rows j
        let P := row.protocol
        quickNativeCodeAllSlots Compile.maskPivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.traceGuard realModelGuard4 realModelNonDegenerateCheck P.domain
          row.aw row.ae serialize i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } }
  have htg_rows : ∀ j : Fin schedule.length, (rows j).protocol.traceGuard = realModelTraceGuard :=
    anyTraceGuard_const U' realModelTraceGuard htg'
  have hRPq_eq : RPq = RPq' := rfl
  -- 4. Sufficiency of `(traceGuard, guard4, nonDegenerateCheck)`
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
      exact compiledRow_withCombinedGuard4_publicCheck_eq_pv c1 w x hist
    rw [hEqP]
    exact hs
  -- 5. Hop 1: `L_upload` (real `upload.rs` keys + emitted client-quick + general store + post-proc)
  --    vs `L_ideal` (ideal uniform keys + permuted `pexecution RPq .real C_live`)
  let mkDraw : (Bytes → State) → (Fin n → Fin 8 → State) →
      ((Fin p → PC50) × (Fin n → Multi.TableSeed (WireMulti.protocols rows))) →
      Draw Unit Bytes State (WireMulti.Seed rows) :=
    fun H K aux => drawWithUpload (WireMulti.protocols rows) H K aux.2
      (Own3.restOf (WireMulti.protocols rows) outside tailSeed aux.1)
  let realObsPost : Draw Unit Bytes State (WireMulti.Seed rows) →
      Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) :=
    fun d => emittedClientQuickCampaignObsStorePost U' fallback entry rel
      s0 stStore avail failure true platform env C' d
  let idealRealPermObsPost : Draw Unit Bytes State (WireMulti.Seed rows) →
      Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) :=
    fun d => projectObs pubOf f pubFinishQueries ()
      (reinsertDeadCalls C effLive 0
        (pobservation (pexecution RPq env .real () C_live (permDraw n (livePerm effLive n) d))))
  let idealRealObsPost : Draw Unit Bytes State (WireMulti.Seed rows) →
      Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) :=
    fun d => projectObs pubOf f pubFinishQueries ()
      (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .real () C_live d)))
  let simObsPost : Draw Unit Bytes State (WireMulti.Seed rows) →
      Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) :=
    fun d => projectObs pubOf f pubFinishQueries ()
      (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d)))
  let F_real := fun H K aux => realObsPost (mkDraw H K aux)
  let F_ideal := fun H K aux => idealRealPermObsPost (mkDraw H K aux)
  let Q := fun H K aux =>
    logReads (HonestCall.execution RPq.base env .real () C_live
      (permDraw n (livePerm effLive n) (mkDraw H K aux))).2
  have hfresh_eq : ∀ H K aux, KeysFresh (seen s0) K → F_real H K aux = F_ideal H K aux := by
    intro H K aux hkf
    dsimp only [F_real, F_ideal, realObsPost, idealRealPermObsPost]
    have hproj := emittedClientQuickCampaignObsStorePost_eq_projectObs U' fallback entry rel
      s0 stStore avail failure true platform env C' (mkDraw H K aux)
    have hcf : CampaignFresh (seen s0) n (mkDraw H K aux) :=
      keysFresh_imp_campaignFresh (WireMulti.protocols rows) (seen s0) H K aux.2
        (Own3.restOf (WireMulti.protocols rows) outside tailSeed aux.1) hkf
    have hcamp := emittedQuickCampaignObsStore_eq_reinsert_of_fresh
      U' fallback entry side rel A hA' realModelEarlyGuard realModelTraceGuard
      cost charges exposed s0 stStore seen ioOk wc callLive avail havLive havDead failure true
      platform mapRow (contents_exact_of_tryReserve tryReserveContents)
      reserve72 hco htz hrange hpair
      sortTotal sortAdopted dedupTotal dedupAdopted
      intoIter mt1 mt2 mt3 zRow (hrev_of_revBits revBits) htry_arr
      hmap hclone hopt64 hunwrap
      (mkGuardLibraryRows2 platform tryReserveContents hmap sortAdopted dedupAdopted optBranch revBits)
      hmapQ (hRevSpec_of_revBits revBits)
      wrap32 wrap64 row32 row64 hasref32
      hAlloc57 hallocGlue havail8 hreturned' htg' haw' hae'
      env (q + n * pubFinishQueries) k n p C hclass (mkDraw H K aux) hcf
    have hprov := quickProviderAllSlots_pobservation_real_eq rows fallback entry side rel
      blankStore blankStore A cost charges exposed env C_live
      (permDraw n (livePerm effLive n) (mkDraw H K aux))
    exact hproj.trans (congrArg (projectObs pubOf f pubFinishQueries ())
      (hcamp.trans (congrArg (reinsertDeadCalls C effLive 0) hprov)))
  have htrace : ∀ H₁ H₂ K aux, (∀ q' ∈ Q H₁ K aux, H₁ q' = H₂ q') →
      F_ideal H₁ K aux = F_ideal H₂ K aux := by
    intro H₁ H₂ K aux hagree
    dsimp only [F_ideal, idealRealPermObsPost]
    have hdraw_eq : permDraw n (livePerm effLive n) (mkDraw H₂ K aux) =
        { permDraw n (livePerm effLive n) (mkDraw H₁ K aux) with oracle := H₂ } := rfl
    rw [hdraw_eq]
    exact congrArg (fun obs => projectObs pubOf f pubFinishQueries () (reinsertDeadCalls C effLive 0 obs))
      (pexecution_real_congr_oracle RPq env () C_live
        (permDraw n (livePerm effLive n) (mkDraw H₁ K aux)) H₂ hagree)
  have hbudget : ∀ H K aux, (Q H K aux).length ≤ ManySpend.CampOwn.phase (q + n * pubFinishQueries) k n p := by
    intro H K aux
    have hq_eq := quickProviderAllSlots_real_reads_le_phase rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
      env
      (statementEnv_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
        ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
      (statementEnv_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
        ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
      (q + n * pubFinishQueries) k n p C_live hclass_live
      (permDraw n (livePerm effLive n) (mkDraw H K aux))
    have hEqRP : RPq = { providerWithAG attAdapter rows fallback entry side rel blankStore blankStore A
        realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
        cost charges serialize exposed with
      base := { (providerWithAG attAdapter rows fallback entry side rel blankStore blankStore A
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
    change (logReads (HonestCall.execution RPq.base env .real () C_live
      (permDraw n (livePerm effLive n) (mkDraw H K aux))).2).length ≤ _
    rw [hEqRP]
    exact hq_eq
  have hL_upload :
      L_upload.mass (fun d => test (realObsPost d)) =
      (uploadRealLaw Dbig outside base program (randAuxLaw (WireMulti.protocols rows) n p ownLaw)).mass
        (fun x => test (F_real x.1 x.2.1 x.2.2)) :=
    law_mass_push_pv _ _ _
  have hL_ideal_perm :
      L_ideal.mass (fun d => test (idealRealPermObsPost d)) =
      (uploadIdealLaw Dbig outside (randAuxLaw (WireMulti.protocols rows) n p ownLaw)).mass
        (fun x => test (F_ideal x.1 x.2.1 x.2.2)) := by
    have hEq := uploadIdealLaw_eq_randLaw (WireMulti.protocols rows) Dbig n p outside tailSeed ownLaw
      (fun d => test (idealRealPermObsPost d))
    exact hEq.symm
  have hhop1 :
      distributionDistance
        (L_upload.mass (fun d => test (realObsPost d)))
        (L_ideal.mass (fun d => test (idealRealPermObsPost d))) ≤
      uploadFreshExtra (ManySpend.CampOwn.phase (q + n * pubFinishQueries) k n p : ℚ) n (seen s0).card := by
    rw [hL_upload, hL_ideal_perm]
    exact rom_upload_keys_game_hop_fresh (seen s0) Dbig outside base program
      (randAuxLaw (WireMulti.protocols rows) n p ownLaw) F_real F_ideal Q
      (ManySpend.CampOwn.phase (q + n * pubFinishQueries) k n p)
      hfresh_eq htrace hbudget test
  -- 6. Exact permutation invariance under `L_ideal` (`livePerm effLive n`)
  have hperm :
      L_ideal.mass (fun d => test (idealRealPermObsPost d)) =
      L_ideal.mass (fun d => test (idealRealObsPost d)) := by
    exact randLaw_mass_perm (WireMulti.protocols rows) Dbig n p outside tailSeed
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) ownLaw
      (livePerm effLive n) (fun d => test (idealRealObsPost d))
  -- 7. Hop 2: Unrounded all-slots privacy bound on `blankStore` (`L_rp = 0`) for `C_live`
  let testWire : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop :=
    fun obs => test (projectObs pubOf f pubFinishQueries () (reinsertDeadCalls C effLive 0 obs))
  have hhop2_raw := privacy_many_payments_quick_real_allSlots_core_unrounded rows fallback entry distinct side rel
    blankStore A
    (anyReady_const U' A hA')
    (anyEarlyGuard_const U' realModelEarlyGuard heg')
    (anyTraceGuard_const U' realModelTraceGuard htg')
    (anyGuard4_const U' (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) hg4')
    hSuf cost charges serialize exposed env
    (statementEnv_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    (statementEnv_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    (q + n * pubFinishQueries) k n p outside tailSeed C_live hclass_live ownLaw testWire
  have hhop2 :
      distributionDistance
        (L_ideal.mass (fun d => test (idealRealObsPost d)))
        (L_ideal.mass (fun d => test (simObsPost d))) ≤
      unroundedAllSlotsBound (q + n * pubFinishQueries) k n p 0 := by
    have hEqR : (fun d => test (idealRealObsPost d)) =
        (fun d => testWire (pobservation (pexecution RPq' env .real () C_live d))) := by
      funext d; dsimp only [idealRealObsPost, testWire]; rw [hRPq_eq]
    have hEqS : (fun d => test (simObsPost d)) =
        (fun d => testWire (pobservation (pexecution RPq' env .simulated () C_live d))) := by
      funext d; dsimp only [simObsPost, testWire]; rw [hRPq_eq]
    rw [hEqR, hEqS]
    exact hhop2_raw
  -- 8. Triangle inequality + exact rational bound (`PvFinalArith.arithmetic_pvfinal_pubFinish`)
  have htri :
      distributionDistance
        (L_upload.mass (fun d => test (realObsPost d)))
        (L_ideal.mass (fun d => test (simObsPost d))) ≤
      distributionDistance
        (L_upload.mass (fun d => test (realObsPost d)))
        (L_ideal.mass (fun d => test (idealRealPermObsPost d))) +
      distributionDistance
        (L_ideal.mass (fun d => test (idealRealObsPost d)))
        (L_ideal.mass (fun d => test (simObsPost d))) := by
    rw [hperm]
    set a := L_upload.mass (fun d => test (realObsPost d))
    set b := L_ideal.mass (fun d => test (idealRealObsPost d))
    set c := L_ideal.mass (fun d => test (simObsPost d))
    simp only [distributionDistance, max_le_iff]
    constructor <;> linarith [le_max_left (a - b) (b - a), le_max_right (a - b) (b - a),
      le_max_left (b - c) (c - b), le_max_right (b - c) (c - b)]
  have harith := arithmetic_pvfinal_pubFinish q k n p (seen s0).card hn1 hn hseen0
  unfold pvFinalUnroundedBound at harith
  change distributionDistance
    (L_upload.mass (fun d => test (realObsPost d)))
    (L_ideal.mass (fun d => test (simObsPost d))) ≤ _
  linarith

/-- **All-Live Specialization (`ioOk = true`, `callLive = fun _ => true`)**:
When the store is healthy (`ioOk = true`) and every call has availability `A`, `skipDeadCalls`
and `reinsertDeadCalls` collapse to the identity and `projectObs` collapses via
`postPExecutionObs_eq_projectObs` so the simulated side is literally
`postPExecutionObs RPq env (fun _ r => r.publicInput) (pubPostFn platform U' fallback) .simulated () C' d`. -/
theorem privacy_rust_page_final_all_live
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
    (S : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State)
    (wc : WalletStoreContract stStore seen true)
    (hseen0 : (seen s0).card ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platform U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 stStore (fun _ k => A k.val) failure true platform env C' d)))
      (L_ideal.mass (fun d => test (postPExecutionObs RPq env pubOf f .simulated () C' d))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  intro U' c0' h0' schedule fallback entry rows distinct serialize side rel env pubOf f C RPq ownLaw Dbig L_upload L_ideal
  have hmain := privacy_rust_page_final
    U c0 h0 hdistinct platform mapRow reserve72 hco htz
    hrange hpair sortAdopted dedupAdopted optBranch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    S s0 stStore seen true wc hseen0
    hAlloc57 halloc havail8 weights_total evaluation_total returned A hA heg htg hg4 hmu hnu
    (fun _ => true) (fun _ k => A k.val) (fun _ _ => rfl) (fun _ h => absurd h (by decide))
    failure ownWallet ownEffects cost charges exposed D q k n p hn1 hn outside tailSeed base program
    C' hclass' test
  dsimp only at hmain
  have heff : (fun _ : Nat => true && true) = (fun _ : Nat => true) := rfl
  have hskip : skipDeadCalls (fun _ => true) C 0 = C := skipDeadCalls_true C 0
  rw [heff, hskip] at hmain
  have hsim : (fun d => test (projectObs pubOf f pubFinishQueries ()
      (reinsertDeadCalls C (fun _ => true) 0 (pobservation (pexecution RPq env .simulated () C d))))) =
      (fun d => test (postPExecutionObs RPq env pubOf f .simulated () C' d)) := by
    funext d
    rw [reinsertDeadCalls_true_pexecution_sim RPq env () C d]
    exact congrArg test (postPExecutionObs_eq_projectObs RPq env pubOf f pubFinishQueries
      (queries_pubPostFn_le platform U' fallback) .simulated () C' d).symm
  rw [hsim] at hmain
  exact hmain

/-- **Emitted `NonceLedger<FS>` Instantiation under HW-SPEC E2 (`LedgerE2Clauses`)**:
Instantiates `PvFinal.privacy_rust_page_final` directly for the emitted Aeneas `NonceLedger<FS>`
store (`NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fs`) under
`LedgerE2Clauses fs fsNames fsSeen ioOk`, for both healthy (`ioOk = true`) and fallible
partial-file-burning (`ioOk = false`) filesystems. -/
theorem privacy_rust_page_final_nonceLedger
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
    -- Emitted NonceLedger<FS> & HW-SPEC E2 wallet file-system clauses
    {FS File Err Kind : Type}
    (fs : NonceLedgerFs FS File Err Kind)
    (fsNames : FS → Finset Name69)
    (fsSeen : FS → Finset State)
    (ioOk : Bool)
    (hE2 : LedgerE2Clauses fs fsNames fsSeen ioOk)
    (l0 : NonceLedger FS File Err Kind)
    (hl0 : (fsSeen l0.fs).card ≤ 2^80)
    -- Allocation & payment properties
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun k : Fin 8 => A k.val)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platform U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let effLive : Nat → Bool := fun i => callLive i && ioOk
    let C_live := skipDeadCalls effLive C 0
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_live side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_live side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel l0
        (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fs)
        avail failure true platform env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d)))))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  privacy_rust_page_final
    U c0 h0 hdistinct platform mapRow reserve72 hco htz
    hrange hpair sortAdopted dedupAdopted optBranch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    (NonceLedger FS File Err Kind) l0
    (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fs)
    (fun l => fsSeen l.fs) ioOk (nonceLedger_walletStoreContract fs fsNames fsSeen ioOk hE2) hl0
    hAlloc57 halloc havail8 weights_total evaluation_total returned A hA heg htg hg4 hmu hnu
    callLive avail havLive havDead failure
    ownWallet ownEffects cost charges exposed D q k n p hn1 hn outside tailSeed base program
    C' hclass' test

/-- **In-Memory Store Instantiation (`inMemoryPairKeyStore` / `InMemoryStateOnlyMaskNonceStore`)**:
Instantiates `PvFinal.privacy_rust_page_final_all_live` with ZERO store/FS contract assumptions
and exact simulated side `postPExecutionObs RPq env pubOf (pubPostFn ...) .simulated () C' d`. -/
theorem privacy_rust_page_final_inMemoryStore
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
    (s0 : Store) (hs0 : s0.length ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn platform U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 inMemoryPairKeyStore (fun _ k => A k.val) failure true platform env C' d)))
      (L_ideal.mass (fun d => test (postPExecutionObs RPq env pubOf f .simulated () C' d))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  privacy_rust_page_final_all_live
    U c0 h0 hdistinct platform mapRow reserve72 hco htz
    hrange hpair sortAdopted dedupAdopted optBranch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    Store s0 inMemoryPairKeyStore pairStoreSeen inMemoryPairKeyStore_contract
    ((pairStoreSeen_card_le s0).trans hs0)
    hAlloc57 halloc havail8 weights_total evaluation_total returned A hA heg htg hg4 hmu hnu
    failure ownWallet ownEffects cost charges exposed D q k n p hn1 hn outside tailSeed base program
    C' hclass' test

#print axioms privacy_rust_page_final
#print axioms privacy_rust_page_final_all_live
#print axioms privacy_rust_page_final_nonceLedger
#print axioms privacy_rust_page_final_inMemoryStore

end PvFinal
end
