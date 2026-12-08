import WrapDCore
import Fix32RelRust

/-!
# WrapDRel — Release Browser-Page Privacy Headlines Directly Over Emitted `WrapD`

The per-call browser-wrapper object is the **unmodified emitted function itself**:
`WrapD.spend.browser_prover.prove_payment_for_publication_with_digest` (`WrapD/Funs.lean:160-262`)
instantiated at `PTOP.R2L.WrapDCore.oracleWrapDDigest` (whose `ProverAspis` bridge is
definitionally `Asm.oracleDigest`), the campaign entropy source `Asm.callEntropy`, and the
emitted wallet nonce store — with **no copy of its body**, **no `AtomicCounter` row**,
**no `ProgressSink` row**, and **no `HostSha256IsRandomOracle` hypothesis**.

## Random-Oracle Model & Thin `HostSha256` Caller
The shipped browser page (`demo-solflare-browser/src/browser_payment.rs` →
`PreparedSpend::prove_browser_progress` → `PreparedSpend::prove_browser`) calls the thin
one-line emitted entry `WrapD.spend.browser_prover.prove_payment_for_publication`
(`WrapD/Funs.lean:266-282`, proved equal by `rfl` in `PTOP.R2L.WrapDCore.thin_hostSha256_caller_eq`):
```lean
def spend.browser_prover.prove_payment_for_publication ... := do
  spend.browser_prover.prove_payment_for_publication_with_digest
    OsEntropy.Insts.EntropySource HostSha256.Insts.Digest32
    StateOnlyMaskNonceStoreInst payment compiled store () () keys
```
The random-oracle model is simply that the shipped page passes `prover::HostSha256` (and
`OsEntropy {}`) where this theorem instantiates `prove_payment_for_publication_with_digest` at
the campaign random-oracle provider `oracleWrapDDigest` (`Asm.oracleDigest`) and campaign
entropy `Asm.callEntropy`.

Derived from `PTOP.R2L.Fix32.privacy_rust_page_release` (and its rounded, `q = 2^100`,
journal-store `jsOpfsJournalStore`, and in-memory `inMemoryPairKeyStore` specializations) via
the family-free decomposition `PTOP.R2L.WrapDCore.wrapD_eq_clientQuick_retry_then_post`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.WrapD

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
open PTOP.R2L.FixKeys PTOP.R2L.FixStore PTOP.R2L.FixQuick PTOP.R2L.FixChain PTOP.R2L.FixWrap
open PTOP.R2L.Fix31 PTOP.R2L.Fix31Live PTOP.R2L.Fix31Rel PTOP.R2L.Fix32
open PTOP.R2L.WrapDCore
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList PvFinal

private abbrev Wire := ManySpend.AttSampler.Wire

private theorem dist_mass_congr_le_wrapd {α : Type} (L : Law α) (f g : α → Prop) (r b : ℚ)
    (hfg : ∀ d, f d = g d)
    (hle : distributionDistance (L.mass g) r ≤ b) :
    distributionDistance (L.mass f) r ≤ b := by
  have heq : f = g := funext hfg
  rw [heq]
  exact hle

private theorem fail_not_ok_w {α : Type} {e : Aeneas.Std.Error} {a : α}
    (h : Aeneas.Std.Result.fail e = ok a) : False := by
  have hm := congrArg Result.match h
  simp only [Result.match.fail, Result.match.ok] at hm
  cases hm

private theorem vis_not_ok_w {α : Type} {i : RustEffect.Input}
    {k : RustEffect.Output i → Result α} {a : α}
    (h : Result.vis i k = ok a) : False := by
  obtain ⟨e, he⟩ := PTOP.R2L.Fix32Core.result_vis_eq_fail i k
  rw [he] at h
  exact fail_not_ok_w h

private theorem div_not_ok_w {α : Type} {a : α}
    (h : (Result.div : Result α) = ok a) : False := by
  have hm := congrArg Result.match h
  simp only [Result.match.div, Result.match.ok] at hm
  cases hm

private theorem bind_congr_right_w {α β : Type} (r : Result α) {k1 k2 : α → Result β}
    (hk : ∀ a, k1 a = k2 a) :
    Aeneas.Std.bind r k1 = Aeneas.Std.bind r k2 := by
  have : k1 = k2 := funext hk
  rw [this]

private theorem extractOk_not_ok_w {α β : Type} (r : Result α) (f : α → β) (d : β)
    (h : ∀ x, r ≠ ok x) : extractOk r f d = d := by
  unfold extractOk
  have hno : ¬ ∃ x, r = ok x := fun ⟨x, hx⟩ => h x hx
  rw [dif_neg hno]

private theorem extractOk_mapRes_w {α β γ : Type} (g : α → β) (r : Result α)
    (f : β → γ) (d : γ) :
    extractOk (mapRes g r) f d = extractOk r (fun a => f (g a)) d := by
  cases r with
  | vis e k =>
    simp only [mapRes_vis]
    rw [extractOk_not_ok_w _ _ _ (fun _ h => vis_not_ok_w h),
        extractOk_not_ok_w _ _ _ (fun _ h => vis_not_ok_w h)]
  | div =>
    simp only [mapRes_div]
    rw [extractOk_not_ok_w _ _ _ (fun _ h => div_not_ok_w h),
        extractOk_not_ok_w _ _ _ (fun _ h => div_not_ok_w h)]
  | ret a =>
    simp only [mapRes_ok]
    rw [extractOk_ok, extractOk_ok]

/-! ## 1. Campaign Observation Directly Over the Emitted `WrapD` Function -/

/-- `(Reply Wire, nextStore)` extracted directly from the unmodified emitted `WrapD` function
`WrapD.spend.browser_prover.prove_payment_for_publication_with_digest` instantiated at
`oracleWrapDDigest` (`Asm.oracleDigest`). -/
def emittedWrapDReplyAndStore {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    Reply Wire × S :=
  extractOk
    (emittedWrapDCall (Asm.callEntropy available failure) stStore payment compiled
      store (Asm.initialCallEntropy pc) H (Asm.sourceCallerKeys pc))
    (fun (res, nextStore) =>
      (match res with
       | .Ok pubOut =>
           let k := pubOut.selected_account_index.val
           some (⟨x, vecToBytes pubOut.proof, (publicCoins pc k).1⟩, k)
       | .Err _ => none,
       nextStore))
    (none, store)

/-- Post-retry nonce store committed by `WrapD` before framing (matching Rust `&mut store`). -/
def emittedWrapDPostRetryStore {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (H : Hash) (pc : PC50) (store : S) : S :=
  extractOk
    (do
      let «public» ← WrapD.spend.browser_prover.public_of
        (fromProverPayment payment) (fromProverCompiled compiled)
      let (_, store1, _, _) ←
        WrapD.aspis_r1_cost_probe.prover.prove_masked_retrying_from_timed_with_digest
          oracleWrapDDigest
          (WrapD.spend.browser_prover.BrowserSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            (fromProverEntropy (Asm.callEntropy available failure)))
          (fromProverStore stStore)
          WrapD.aspis_r1_cost_probe.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          «public» (fromProverCompiled compiled) WrapD.aspis_r1_cost_probe.transport.Variant.S2
          H store { keys := Asm.sourceCallerKeys pc, entered := 0#usize, entropy := Asm.initialCallEntropy pc } ()
      ok store1)
    id store

/-- Per-call browser wrapper call directly over the emitted `WrapD` function. -/
def emittedWrapDCallObs {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    Reply Wire × S :=
  ((emittedWrapDReplyAndStore stStore payment compiled available failure x H pc store).1,
   emittedWrapDPostRetryStore stStore payment compiled available failure H pc store)

/-- Direct single-stage campaign loop (identical to `Fix31ObjWrapper.campaignLoopDirect`,
reproduced here so `WrapDRel` has zero dependency on `WrapAspis`). -/
def campaignLoopDirectD
    {Secrets Public Witness Request Wire PubOut Q A Ctx PStore Seed : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (callFn : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply PubOut × PStore)
    (env : Environment Public Witness Wire Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) :
    PostCampaign Public Witness Request Wire PubOut Q A Ctx →
    Ctx → PStore → Nat → Nat → Nat →
    Bool × List (PostSeen Public Request Wire PubOut Q A Ctx)
  | .stop b, _, _, _, _, _ => (b, [])
  | .ask q next, c, store, i, j, o =>
      let z := campaignLoopDirectD publicOf allowed relation callFn env d (next (d.oracle q)) c store i j o
      (z.1, .answer q (d.oracle q) :: z.2)
  | .call r deliver next, c, store, i, j, o =>
      let x := publicOf d.family c r
      let (out, nextStore) :=
        if @decide (allowed c r) (Classical.propDecidable _) then
          callFn i c r x d.oracle (d.samplerCoins i) store
        else (none, store)
      match deliver with
      | false =>
          let tail := campaignLoopDirectD publicOf allowed relation callFn env d
            (next none) c nextStore (i + 1) j o
          (tail.1, .called r :: tail.2)
      | true =>
          let tail := campaignLoopDirectD publicOf allowed relation callFn env d
            (next (some out)) c nextStore (i + 1) j o
          (tail.1, .called r :: .reply out :: tail.2)
  | .prove x w next, c, store, i, j, o =>
      let prog :=
        if @decide (relation x w) (Classical.propDecidable _) then
          env.ownProve c x w (d.ownCoins o)
        else .done none
      let z := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
        (Ctx := Ctx) d.oracle true prog
      let tail := campaignLoopDirectD publicOf allowed relation callFn env d (next z.1) c store i j (o + 1)
      (tail.1, z.2.map seenToPostSeen ++ .proved x z.1 :: tail.2)
  | .submit submitCode next, c, store, i, j, o =>
      let z := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
        (Ctx := Ctx) d.oracle true submitCode
      let v := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
        (Ctx := Ctx) d.oracle false (env.verify z.1)
      let tail := campaignLoopDirectD publicOf allowed relation callFn env d (next v.1) c store i (j + 1) o
      (tail.1, z.2.map seenToPostSeen ++ .verdict z.1 v.1 :: tail.2)
  | .advance proposed next, c, store, i, j, o =>
      let c' := env.contextStep c proposed
      let tail := campaignLoopDirectD publicOf allowed relation callFn env d next c' store i j o
      (tail.1, .context c' :: tail.2)

private theorem campaignLoopDirectD_eq_campaignLoopPost
    {Secrets Public Witness Request Wire PubOut Q A Ctx PStore Seed : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (callFnDirect : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply PubOut × PStore)
    (callFnCore : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply Wire × PStore)
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut))
    (env : Environment Public Witness Wire Q A Ctx Seed)
    (d : Draw Secrets Q A Seed)
    (hcall : ∀ i c r sc store,
      let x := publicOf d.family c r
      let core := callFnCore i c r x d.oracle sc store
      callFnDirect i c r x d.oracle sc store =
        (match core.1 with
         | none => none
         | some w => ManySpend.TraceFold.evalProgram d.oracle (f (pubOf c r) w),
         core.2)) :
    ∀ (C' : PostCampaign Public Witness Request Wire PubOut Q A Ctx)
      (c : Ctx) (store : PStore) (i j o : Nat),
      campaignLoopDirectD publicOf allowed relation callFnDirect env d C' c store i j o =
      campaignLoopPost publicOf allowed relation callFnCore pubOf f env d C' c store i j o := by
  intro C'
  induction C' with
  | stop b => intro _ _ _ _ _; rfl
  | ask q next ih =>
    intro c store i j o
    unfold campaignLoopDirectD campaignLoopPost
    rw [ih (d.oracle q) c store i j o]
  | call r deliver next ih =>
    intro c store i j o
    unfold campaignLoopDirectD campaignLoopPost
    dsimp only
    by_cases hal : allowed c r
    · simp only [hal, decide_true, ↓reduceIte]
      have hc := hcall i c r (d.samplerCoins i) store
      dsimp only at hc
      rw [hc]
      cases hcore1 : (callFnCore i c r (publicOf d.family c r) d.oracle (d.samplerCoins i) store).1 with
      | none =>
        cases deliver with
        | false => dsimp only; rw [ih none c _ (i + 1) j o]
        | true => dsimp only; rw [ih (some none) c _ (i + 1) j o]
      | some w =>
        cases deliver with
        | false => dsimp only; rw [ih none c _ (i + 1) j o]
        | true => dsimp only; rw [ih (some _) c _ (i + 1) j o]
    · simp only [hal, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases deliver with
      | false => dsimp only; rw [ih none c store (i + 1) j o]
      | true => dsimp only; rw [ih (some none) c store (i + 1) j o]
  | prove x w next ih =>
    intro c store i j o
    unfold campaignLoopDirectD campaignLoopPost
    dsimp only
    rw [ih _ c store i j (o + 1)]
  | submit submitCode next ih =>
    intro c store i j o
    unfold campaignLoopDirectD campaignLoopPost
    dsimp only
    rw [ih _ c store i (j + 1) o]
  | advance proposed next ih =>
    intro c store i j o
    unfold campaignLoopDirectD campaignLoopPost
    dsimp only
    rw [ih (env.contextStep c proposed) store i j o]

/-- **Single-stage browser-page campaign observation directly over the emitted `WrapD` function**
`WrapD.spend.browser_prover.prove_payment_for_publication_with_digest`. -/
def emittedWrapDCampaignObs {S : Type}
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) :=
  let rows := compiledRows (anyTable U')
  campaignLoopDirectD
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun i _ _ x H sc store =>
      if dupAbort && decide (∃ a b : Fin 8, a ≠ b ∧
          (publicCoins sc.realCoins a.val).1 = (publicCoins sc.realCoins b.val).1) then
        (none, store)
      else
        let idx := Multi.lookup rows fallback x
        emittedWrapDCallObs stStore
          (anyTable U')[idx].payment (compiledOfTable U' idx)
          (avail i) (failure i) x H sc.realCoins store)
    env d C' () s0 0 0 0

/-! ## 2. Unconditional Per-Call and Campaign Equality to `Fix32` Rust-Page Release (ZERO Hypotheses) -/

private theorem clientQuickPostFinish_eq_pubFinishBytes {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (H : Hash)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S) :
    clientQuickPostFinish pub compiled H rp store1 =
    mapRes
      (fun res =>
        (match res with
         | .Ok framed =>
             core.result.Result.Ok
               ({ proof := framed
                  selected_account_index := Std.Usize.wrapping_sub rp.attempts 1#usize
                  attempts := rp.attempts
                  audit := rp.audit } :
                 ProverAspis.RealR1_client.publication.Publication)
         | .Err e => core.result.Result.Err e,
         store1))
      (pubFinishBytesWith Asm.oracleDigest H pub
        compiled.public_statement.candidate_afterstate (alloc.vec.Vec.deref rp.proof)) := by
  unfold clientQuickPostFinish pubFinishBytesWith RealR1_client.publication.frame_for_publication
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, mapRes_bind]
  apply bind_congr_right_w; intro rpack
  cases rpack with
  | Err e => simp [mapRes_ok]
  | Ok body =>
    simp only [mapRes_bind]
    apply bind_congr_right_w; intro rver
    cases rver with
    | Err e => simp [mapRes_ok]
    | Ok u =>
      simp only [mapRes_bind]
      apply bind_congr_right_w; intro pb
      by_cases hneq : (alloc.vec.Vec.len body != pb) = true
      · simp [hneq, mapRes_ok]
      · simp only [hneq, Bool.false_eq_true, ite_false, mapRes_bind]
        apply bind_congr_right_w; intro renc
        cases renc with
        | Err e => simp [mapRes_ok]
        | Ok pref =>
          simp only [Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, mapRes_bind]
          apply bind_congr_right_w; intro prf
          apply bind_congr_right_w; intro prf1
          simp [mapRes_ok]

/-- **Per-Call Wire-Reply Equality (ZERO Wrapper Hypotheses)**:
On EVERY input (every `Ok`, every `Err`, every `fail`/`div`), the wire reply `.1` of
`emittedWrapDReplyAndStore` equals `pubPostProcessWith Asm.oracleDigest H` applied to
`emittedRetryReplyAndStoreGen`. -/
theorem emittedWrapDReply_eq_pvfinal_post {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    (emittedWrapDReplyAndStore stStore payment compiled available failure x H pc store).1 =
      pubPostProcessWith Asm.oracleDigest H
        (I3.publicOf32 payment compiled) compiled.public_statement.candidate_afterstate
        (emittedRetryReplyAndStoreGen stStore
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          (I3.publicOf32 payment compiled) compiled available failure x H pc store).1 := by
  unfold emittedWrapDReplyAndStore emittedRetryReplyAndStoreGen
  rw [wrapD_eq_clientQuick_retry_then_post]
  have hpub : publicOfPayment payment compiled = I3.publicOf32 payment compiled := by
    cases payment <;> rfl
  rw [hpub]
  dsimp only [Asm.initPublicationSecrets]
  cases hcore :
      prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy available failure))
        stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 payment compiled) compiled ProverAspis.transport.Variant.S2
        H store { keys := Asm.sourceCallerKeys pc, entered := 0#usize, entropy := Asm.initialCallEntropy pc } () with
  | vis e k =>
    simp only [Aeneas.Std.bind_vis]
    rw [extractOk_not_ok_w _ _ _ (fun _ h => vis_not_ok_w h),
        extractOk_not_ok_w _ _ _ (fun _ h => vis_not_ok_w h)]
    rfl
  | div =>
    simp only [Aeneas.Std.bind_div]
    rw [extractOk_not_ok_w _ _ _ (fun _ h => div_not_ok_w h),
        extractOk_not_ok_w _ _ _ (fun _ h => div_not_ok_w h)]
    rfl
  | ret quad =>
    rcases quad with ⟨res, store1, provider, chk1⟩
    simp only [Aeneas.Std.bind_ok]
    rw [extractOk_ok]
    cases res with
    | Err e =>
      simp only [mapRes_ok]
      rw [extractOk_ok]
      rfl
    | Ok rp =>
      dsimp only
      have ⟨_, hlo, _⟩ := PTOP.R2L.WrapDCore.retrying_pub_entered_and_bounds
        Asm.oracleDigest (Asm.callEntropy available failure) stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 payment compiled) compiled H store
        { keys := Asm.sourceCallerKeys pc, entered := 0#usize, entropy := Asm.initialCallEntropy pc } ()
        rp store1 provider chk1 hcore
      rw [clientQuickPostFinish_eq_pubFinishBytes, mapRes_comp, extractOk_mapRes_w]
      dsimp only [pubPostProcessWith]
      rw [bytesToSlice_vecToBytes]
      dsimp only
      have hsub : (Std.Usize.wrapping_sub rp.attempts 1#usize).val = rp.attempts.val - 1 := by
        have hlt : rp.attempts.val < 2 ^ System.Platform.numBits := rp.attempts.hBounds
        have h1 : (1#usize).val = 1 := by decide
        have hbv : (Std.Usize.wrapping_sub rp.attempts 1#usize).val =
            (2 ^ System.Platform.numBits - (1#usize).val + rp.attempts.val) % 2 ^ System.Platform.numBits := by
          unfold Std.Usize.wrapping_sub UScalar.wrapping_sub
          simp only [UScalar.val, BitVec.toNat_sub]
          rfl
        rw [h1] at hbv
        rw [hbv]
        have hsum : 2 ^ System.Platform.numBits - 1 + rp.attempts.val =
            2 ^ System.Platform.numBits + (rp.attempts.val - 1) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      cases hpf : pubFinishBytesWith Asm.oracleDigest H (I3.publicOf32 payment compiled)
          compiled.public_statement.candidate_afterstate (alloc.vec.Vec.deref rp.proof) with
      | vis e k =>
        rw [extractOk_not_ok_w _ _ _ (fun _ h => vis_not_ok_w h),
            extractOk_not_ok_w _ _ _ (fun _ h => vis_not_ok_w h)]
      | div =>
        rw [extractOk_not_ok_w _ _ _ (fun _ h => div_not_ok_w h),
            extractOk_not_ok_w _ _ _ (fun _ h => div_not_ok_w h)]
      | ret rfin =>
        rw [extractOk_ok, extractOk_ok]
        cases rfin with
        | Err e => rfl
        | Ok framed =>
          dsimp only [WrapD.Bridge.mapCoreResult, WrapD.Bridge.fromProverPublication]
          simp [hsub]

/-- **Per-Call Post-Retry Store Equality (ZERO Wrapper Hypotheses)**. -/
theorem emittedWrapDPostRetryStore_eq_clientQuick {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    emittedWrapDPostRetryStore stStore payment compiled available failure H pc store =
    (emittedRetryReplyAndStoreGen stStore
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (I3.publicOf32 payment compiled) compiled available failure x H pc store).2 := by
  obtain ⟨wpub, hwpub, hto⟩ := wrapD_public_of_eq_publicOfPayment payment compiled
  have hpub : publicOfPayment payment compiled = I3.publicOf32 payment compiled := by
    cases payment <;> rfl
  rw [hpub] at hto
  unfold emittedWrapDPostRetryStore emittedRetryReplyAndStoreGen
  simp only [hwpub, Aeneas.Std.bind_ok]
  rw [wrapD_retry_eq_clientQuick (Asm.callEntropy available failure) stStore
    (I3.publicOf32 payment compiled) compiled H store (Asm.sourceCallerKeys pc)
    (Asm.initialCallEntropy pc) wpub hto]
  dsimp only [Asm.initPublicationSecrets]
  cases hcore :
      prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy available failure))
        stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 payment compiled) compiled ProverAspis.transport.Variant.S2
        H store { keys := Asm.sourceCallerKeys pc, entered := 0#usize, entropy := Asm.initialCallEntropy pc } () with
  | vis e k =>
    simp only [mapRes_vis, Aeneas.Std.bind_vis]
    rw [extractOk_not_ok_w _ _ _ (fun _ h => vis_not_ok_w h),
        extractOk_not_ok_w _ _ _ (fun _ h => vis_not_ok_w h)]
  | div =>
    simp only [mapRes_div, Aeneas.Std.bind_div]
    rw [extractOk_not_ok_w _ _ _ (fun _ h => div_not_ok_w h),
        extractOk_not_ok_w _ _ _ (fun _ h => div_not_ok_w h)]
  | ret quad =>
    rcases quad with ⟨res, store1, provider, chk1⟩
    simp only [mapRes_ok, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [extractOk_ok, extractOk_ok]
    rfl

/-- **Campaign-Level Pointwise Equality (ZERO Wrapper Hypotheses)**:
On EVERY draw `d`, the single-stage browser-page campaign observation directly over the
unmodified emitted `WrapD` function equals the Rust-page release campaign observation
`emittedClientQuickCampaignObsStorePost`. -/
theorem emittedWrapDCampaignObs_eq_rust_page_release {S : Type}
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (s0 : S) (stStore : StateOnlyMaskNonceStore S)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    emittedWrapDCampaignObs U' fallback entry rel s0 stStore avail failure dupAbort env C' d =
    emittedClientQuickCampaignObsStorePost U' fallback entry rel s0 stStore avail failure
      dupAbort platformWord_holds env C' d := by
  unfold emittedWrapDCampaignObs emittedClientQuickCampaignObsStorePost
  dsimp only
  apply campaignLoopDirectD_eq_campaignLoopPost
  intro i c r sc store
  dsimp only
  split
  · rfl
  · rename_i hndup
    set idx := Multi.lookup (compiledRows (anyTable U')) fallback r.publicInput
    have hrep := emittedWrapDReply_eq_pvfinal_post stStore
      (anyTable U')[idx].payment (compiledOfTable U' idx)
      (avail i) (failure i) r.publicInput d.oracle sc.realCoins store
    have hpost := emittedWrapDPostRetryStore_eq_clientQuick stStore
      (anyTable U')[idx].payment (compiledOfTable U' idx)
      (avail i) (failure i) r.publicInput d.oracle sc.realCoins store
    apply Prod.ext
    · dsimp only [emittedWrapDCallObs]
      rw [hrep]
      have hpub : I3.publicOf32 (anyTable U')[idx].payment (compiledOfTable U' idx) = compiledPubOf U' idx := rfl
      rw [hpub]
      cases hcr : (emittedRetryReplyAndStoreGen stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (compiledPubOf U' idx) (compiledOfTable U' idx)
        (avail i) (failure i) r.publicInput d.oracle sc.realCoins store).1 with
      | none => rfl
      | some w =>
        exact (evalProgram_pubPostFn platformWord_holds U' fallback r.publicInput w d.oracle).symm
    · dsimp only [emittedWrapDCallObs]
      exact hpost

/-! ## 3. Release Browser-Page Privacy Headline (`PTOP.R2L.WrapD.privacy_browser_page_release`) -/

/-- **Release Browser-Page Privacy Headline Directly Over Emitted `WrapD`** (exact unrounded
bound `releasePrivacyBound q k n p (seen s0).card`; ZERO `AtomicCounter`, ZERO `ProgressSink`,
ZERO `HostSha256IsRandomOracle`, ZERO `PlatformWord64`). -/
theorem privacy_browser_page_release
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    -- Rust stdlib & zeroize library rows (36 rows; zero wrapper rows, zero PlatformWord64)
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    -- General per-reservation wallet nonce store contract
    (S UA : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State)
    (availState : S → UA)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    -- Finite host allocation success (3 pure try_reserve_exact rows)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    -- Per-payment compilation, guards, availability & uniform OS RNG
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
    -- Per-call mid-retry RNG availability schedule (slot 0 only for havBelow)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    -- Campaign parameters
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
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
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 stStore avail failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (seen s0).card :=
  dist_mass_congr_le_wrapd _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (PTOP.R2L.Fix32.privacy_rust_page_release U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits
      tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
      hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA heg htg hg4 hmu hnu rngCap avail havBelow havFail failure
      ownWallet ownEffects cost charges exposed D q k n p outside tailSeed base program C' hclass' test)

/-! ## 4. Rounded & `q = 2^100` Evaluated Corollaries -/

theorem privacy_browser_page_release_rounded
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (S UA : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (availState : S → UA)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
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
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20)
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
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 stStore avail failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 :=
  dist_mass_congr_le_wrapd _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (PTOP.R2L.Fix32.privacy_rust_page_release_rounded U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits
      tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
      hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hseen0 hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA heg htg hg4 hmu hnu rngCap avail havBelow havFail failure
      ownWallet ownEffects cost charges exposed D q k n p hn1 hn outside tailSeed base program C' hclass' test)

theorem privacy_browser_page_release_q100_n1
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (S UA : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (availState : S → UA)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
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
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin 1 → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' (2 ^ 100) 0 1 0)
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
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) 0
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env 1 0 outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig 1 0 outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env 1 0 outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 stStore avail failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      (1001 : ℚ) / (1000 * 2 ^ 59) :=
  dist_mass_congr_le_wrapd _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (PTOP.R2L.Fix32.privacy_rust_page_release_q100_n1 U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits
      tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
      hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hseen0 hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA heg htg hg4 hmu hnu rngCap avail havBelow havFail failure
      ownWallet ownEffects cost charges exposed D outside tailSeed base program C' hclass' test)

theorem privacy_browser_page_release_q100_n20
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (S UA : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (availState : S → UA)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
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
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin (2 ^ 20) → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' (2 ^ 100) 0 (2 ^ 20) 0)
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
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) 0
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env (2 ^ 20) 0 outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig (2 ^ 20) 0 outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env (2 ^ 20) 0 outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 stStore avail failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      (103 : ℚ) / (100 * 2 ^ 39) :=
  dist_mass_congr_le_wrapd _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (PTOP.R2L.Fix32.privacy_rust_page_release_q100_n20 U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits
      tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
      hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
      S UA s0 stStore seen availState ioOk ioNext wc hseen0 hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA heg htg hg4 hmu hnu rngCap avail havBelow havFail failure
      ownWallet ownEffects cost charges exposed D outside tailSeed base program C' hclass' test)

/-! ## 5. Journal-Store (`jsOpfsJournalStore`) & In-Memory-Store (`inMemoryPairKeyStore`) Instances -/

theorem privacy_browser_page_release_jsOpfs
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (s0 : JsOpfsState)
    (appendOk partialRecord : Nat → Bool) (stopOnError : Bool)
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
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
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
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A)
      (jsOpfsIoOk appendOk) (jsOpfsIoNext appendOk stopOnError) C 0 (jsOpfsAvailState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 (jsOpfsJournalStore appendOk partialRecord stopOnError) avail failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) (jsOpfsIoOk appendOk) (jsOpfsIoNext appendOk stopOnError)
          C 0 (jsOpfsAvailState s0)
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (jsOpfsSeen s0).card :=
  dist_mass_congr_le_wrapd _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (PTOP.R2L.Fix32.privacy_rust_page_release_jsOpfs U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits
      tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
      hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
      s0 appendOk partialRecord stopOnError hAlloc57 halloc havail8 weights_total
      evaluation_total returned A hA heg htg hg4 hmu hnu rngCap avail havBelow havFail failure
      ownWallet ownEffects cost charges exposed D q k n p outside tailSeed base program C' hclass' test)

theorem privacy_browser_page_release_inMemoryStore
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (s0 : Store)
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
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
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
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c tryReserveContents) htz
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
    let f := pubPostFn platformWord_holds U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) (fun _ : Unit => true) (fun _ : Unit => ()) C 0 ()
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_mask side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedWrapDCampaignObs U' fallback entry rel
        s0 inMemoryPairKeyStore avail failure true env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (maskObs allowedB rngCap (aCap A) (fun _ : Unit => true) (fun _ : Unit => ()) C 0 ()
          (pobservation (pexecution RPq env .simulated () C_mask d)))))) ≤
      releasePrivacyBound q k n p (pairStoreSeen s0).card :=
  dist_mass_congr_le_wrapd _ _ _ _ _
    (fun d => congrArg test (emittedWrapDCampaignObs_eq_rust_page_release _ _ _ _ _ _ _ _ _ _ _ d))
    (PTOP.R2L.Fix32.privacy_rust_page_release_inMemoryStore U c0 h0 hdistinct harrayMap reserve72 hco htz
      hrange hpair sortAdopted dedupAdopted optBranch revBits
      tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
      hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
      s0 hAlloc57 halloc havail8 weights_total evaluation_total returned A hA heg htg hg4 hmu hnu
      rngCap avail havBelow havFail failure ownWallet ownEffects cost charges exposed D q k n p
      outside tailSeed base program C' hclass' test)

end PTOP.R2L.WrapD
end
