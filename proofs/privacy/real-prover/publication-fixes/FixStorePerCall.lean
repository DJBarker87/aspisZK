import FixStoreContract
import FixStoreParam
import R2LRepairJoinTarget

/-!
# FixStorePerCall — Generalized Per-Call Equality (NO `hres_agree`, ANY `StoreTotal`, ANY `avail`)

Using `FixStoreParam.prove_masked_attempt_timed_same_bool`, proves for ANY store state type
`S : Type`, ANY `stStore : StateOnlyMaskNonceStore S` satisfying `StoreTotal` (no `hres_agree`),
and ANY per-call availability `avail : Fin 8 → Fin 16 → Bool` & `failure`:
1. `emittedRetryReplyAndStoreGen_eq_modelStore_core` (abstract `C, D, s`, zero concrete unfolding)
   and `emittedRetryReplyAndStoreGen_eq_modelStore` (compiled payment `c`): exact wire reply and
   next store equality between emitted `prover.prove_masked_retrying_from_timed_with_digest`
   (with `nonDegenerateCheckInst`) and the generalized model call `honestCallStore21`.
2. `honestCallStore21_eq_of_fresh_true`: fresh-nonce agreement between ANY two
   `WalletStoreContract ... true` stores (in particular, `InMemoryStateOnlyMaskNonceStore` or
   healthy emitted `NonceLedger<F>` vs `modelNonceStore`).
3. `honestCallStore21_fresh_false`: fresh-nonce wire reply `none` under `WalletStoreContract ... false`
   (emitted `NonceLedger<F>` under I/O failures, allowing partial burned files & `last_error`).
4. `honestCallStore21_avail0_false`: call-level OS-RNG outage at attempt 0 returns `(none, st)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

noncomputable section
namespace PTOP.R2L.FixStore

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList

attribute [local irreducible] PVSim.Causal.materialCode PVSim.Causal.afterPrelude614m
  Compile.unissuedPublic CompileB.sourceTerminal compactProofVecOfPublication

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Generalized Model Call (`honestCallStore21`) & Emitted Call (`emittedRetryReplyAndStoreGen`) -/

/-- Override only the per-attempt availability of a `CompiledPayment`'s `effects`.
Does NOT touch `c.payment` or `c.compiled` (the Rust inputs). -/
def withPaymentAvail (c : CompiledPayment) (avail : Fin 8 → Fin 16 → Bool) : CompiledPayment :=
  { c with effects :=
      { c.effects with data := fun k =>
          { c.effects.data k with
            available := if h : k < 8 then avail ⟨k, h⟩ else (c.effects.data k).available } } }

/-- Generalized model retry loop parameterized by an arbitrary deterministic store transition
`step : S → State → State → Bool × S` and per-call availability `avail : Fin 8 → Fin 16 → Bool`. -/
def callStore21 {C D S : Type} (s : CallInputs21 C D)
    (step : S → State → State → Bool × S) (avail : Fin 8 → Fin 16 → Bool)
    (H : Hash) (pc : PC50) : Nat → Nat → S → CallOutcome21 × S
  | 0, _, store => (.exhausted, store)
  | fuel + 1, k, store =>
    if hk : k < 8 then
      match getSecrets (coinsOf50 pc ⟨k, hk⟩) (avail ⟨k, hk⟩) with
      | .error os => (.terminal (if os then .entropyOS else .entropyZero), store)
      | .ok sec =>
        let dig := answer H (ExtraFrame.statement s.publicInput.pubBytes)
        let res := step store dig sec.nonce
        if !res.1 then
          (.terminal .reservation, res.2)
        else
          let r := (eval H (attemptCode21 (withCoins50 s pc) k [])).2
          match r.outcome with
          | .published p => (.published k p, res.2)
          | .terminal why => (.terminal why, res.2)
          | .refused _ => callStore21 s step avail H pc fuel (k + 1) res.2
    else (.exhausted, store)

/-- Top-level generalized model call (8-attempt retry loop with `publicPrecheck21`). -/
def honestCallStore21 {C D S : Type} (s : CallInputs21 C D)
    (step : S → State → State → Bool × S) (avail : Fin 8 → Fin 16 → Bool)
    (H : Hash) (pc : PC50) (store : S) : CallOutcome21 × S :=
  if publicPrecheck21 (withCoins50 s pc) then
    callStore21 s step avail H pc 8 0 store
  else (precheckFailure21 (withCoins50 s pc), store)

/-- Wire reply extracted from a `CallOutcome21` (matching `AttProvider.nativeReply`). -/
def outcomeWireReply (serialize : Serializer8) (x : AspisRR.Public) (pc : PC50) :
    CallOutcome21 → Reply Wire
  | .published k p => some (ManySpend2.AspisPublication.wire serialize x p (publicCoins pc k).1, k)
  | _ => none

theorem outcomeWireReply_eq_nativeReply (serialize : Serializer8) (x : AspisRR.Public)
    (pc : PC50) (r : CallResult21) :
    outcomeWireReply serialize x pc r.outcome = AttProvider.nativeReply serialize x pc r := by
  unfold outcomeWireReply AttProvider.nativeReply
  cases r.outcome <;> rfl

/-- Generalized emitted Rust retry-entry step over an arbitrary store type `S : Type` and
`stStore : StateOnlyMaskNonceStore S`. -/
def emittedRetryReplyAndStoreGen {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (chk : prover.AttemptCheck Unit)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    Reply Wire × S :=
  extractOk
    (prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (Asm.callEntropy available failure))
      stStore chk pub compiled transport.Variant.S2 H store (Asm.initPublicationSecrets pc) ())
    (fun (res, nextStore, _, _) =>
      (match res with
       | .Ok rp =>
           let k := rp.attempts.val - 1
           some (⟨x, vecToBytes rp.proof, (publicCoins pc k).1⟩, k)
       | .Err _ => none,
       nextStore))
    (none, store)

/-! ## 2. Abstract Core Per-Call Equality (Zero Concrete Unfolding) -/

private theorem callStore21_published_lt {C D S : Type} (s : CallInputs21 C D)
    (step : S → State → State → Bool × S) (avail : Fin 8 → Fin 16 → Bool)
    (H : Hash) (pc : PC50) :
    ∀ (fuel k : Nat) (store : S) (k' : Nat) (p : PVSim.Causal.Publication),
      k + fuel = 8 →
      (callStore21 s step avail H pc fuel k store).1 = .published k' p →
      k' < 8 := by
  intro fuel
  induction fuel with
  | zero => intro k store k' p _ h; simp [callStore21] at h
  | succ fuel ih =>
    intro k store k' p hk h
    have hklt : k < 8 := by omega
    simp only [callStore21, hklt, ↓reduceDIte] at h
    cases hg : getSecrets (coinsOf50 pc ⟨k, hklt⟩) (avail ⟨k, hklt⟩) with
    | error os => simp [hg] at h
    | ok sec =>
      simp only [hg] at h
      split at h
      · simp at h
      · cases ho : (eval H (attemptCode21 (withCoins50 s pc) k [])).2.outcome with
        | published p0 =>
          simp only [ho] at h
          cases h
          exact hklt
        | terminal why => simp [ho] at h
        | refused reason =>
          simp only [ho] at h
          exact ih (k + 1) _ k' p (by omega) h

private theorem reserve_self_eq_none (dig nonce : State) :
    PVSim.Prelude.reserve dig nonce [(dig, nonce)] = none := by
  have h : ∃ old ∈ ([(dig, nonce)] : Store), old.2 = nonce := ⟨(dig, nonce), List.mem_cons_self, rfl⟩
  simp only [PVSim.Prelude.reserve, h, ↓reduceIte]

private theorem reserve_nil_eq_some (dig nonce : State) :
    PVSim.Prelude.reserve dig nonce [] = some [(dig, nonce)] := by
  have h : ¬ ∃ old ∈ ([] : Store), old.2 = nonce := by rintro ⟨old, h, _⟩; cases h
  simp only [PVSim.Prelude.reserve, h, ↓reduceIte, List.nil_append]

private theorem eval_reads_eq_oracle {α : Type} (H : Hash)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α) :
    ∀ e ∈ (eval H p).1, e.2 = H e.1 := by
  induction p with
  | done _ => intro e he; cases he
  | ask q k ih =>
    intro e he
    simp only [eval, List.mem_cons] at he
    rcases he with rfl | he'
    · rfl
    · exact ih (H q) e he'

private theorem received_eq_of_mem_of_oracle (H : Hash) (tr : List (Bytes × State)) (a : Bytes)
    (hmem : (a, H a) ∈ tr) (hor : ∀ e ∈ tr, e.2 = H e.1) :
    received tr a = H a := by
  unfold received
  cases hfind : tr.reverse.find? (fun q => decide (q.1 = a)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind (a, H a) (List.mem_reverse.mpr hmem)
    exact absurd (by simp : decide ((a, H a).1 = a) = true) hnone
  | some e =>
    have he_mem : e ∈ tr := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
    have he_pred : decide (e.1 = a) = true := List.find?_some (p := fun q : Bytes × State => decide (q.1 = a)) hfind
    have he_eq : e.1 = a := of_decide_eq_true he_pred
    simp only [Option.map_some, Option.getD_some, hor e he_mem, he_eq]

private theorem preludeCode_refused_mem (H : Hash) (st : Statement) (w : PVSim.Prelude.Witness)
    (coins : Coins) (enc : Encoder480) (avail_k : Fin 16 → Bool) (sec : Secrets)
    (dig : State) (hdig : H (ExtraFrame.statement st.pub.pubBytes).address = dig)
    (hg : getSecrets coins avail_k = .ok sec) :
    (eval H (preludeCode st w coins enc avail_k [(dig, sec.nonce)])).1 =
      [((ExtraFrame.statement st.pub.pubBytes).address, dig),
       ((ExtraFrame.precommit st.pub.pubBytes st.variant dig sec.nonce).address,
        H (ExtraFrame.precommit st.pub.pubBytes st.variant dig sec.nonce).address)] ∧
    (eval H (preludeCode st w coins enc avail_k [(dig, sec.nonce)])).2.outcome =
      .Rejected .reservation := by
  have hres : PVSim.Prelude.reserve dig sec.nonce [(dig, sec.nonce)] = none :=
    reserve_self_eq_none dig sec.nonce
  unfold preludeCode
  rw [hg]
  simp only [askAll, eval, answerAt, List.getElem?_cons_zero, Option.getD_some,
    hdig, List.nil_append, List.cons_append, hres]
  exact ⟨trivial, trivial⟩

private theorem attemptCode21_refused_store_mem {C D : Type} (s : CallInputs21 C D)
    (pc : PC50) (H : Hash) (k : Fin 8) (avail_k : Fin 16 → Bool) (sec : Secrets)
    (havail : (s.data k.val).available = avail_k)
    (hg : getSecrets (coinsOf50 pc k) avail_k = .ok sec) :
    let dig := answer H (ExtraFrame.statement s.publicInput.pubBytes)
    (eval H (attemptCode21 (withCoins50 s pc) k.val [(dig, sec.nonce)])).2.outcome =
      .terminal .reservation := by
  intro dig
  have hcoins : ((withCoins50 s pc).data k.val).coins = coinsOf50 pc k := by
    simp only [withCoins50, k.isLt, ↓reduceDIte]
  have hav : ((withCoins50 s pc).data k.val).available = avail_k := by
    simp only [withCoins50, k.isLt, ↓reduceDIte, havail]
  have hwit : ((withCoins50 s pc).data k.val).witness = (s.data k.val).witness := by
    simp only [withCoins50, k.isLt, ↓reduceDIte]
  have henc : ((withCoins50 s pc).data k.val).encoder = (s.data k.val).encoder := by
    simp only [withCoins50, k.isLt, ↓reduceDIte]
  have hpre_reads : (eval H (preludeProgram14m (attemptData7 (backbone21 (withCoins50 s pc)).data k.val [(dig, sec.nonce)])
      (withCoins50 s pc).publicInput)).1 =
      [((ExtraFrame.statement s.publicInput.pubBytes).address, dig),
       ((ExtraFrame.precommit s.publicInput.pubBytes s.variant dig sec.nonce).address,
        H (ExtraFrame.precommit s.publicInput.pubBytes s.variant dig sec.nonce).address)] := by
    unfold preludeProgram14m attemptData7 backbone21
    dsimp only
    rw [hcoins, hav, hwit, henc]
    exact (preludeCode_refused_mem H ⟨s.publicInput, s.variant⟩ (s.data k.val).witness
      (coinsOf50 pc k) (s.data k.val).encoder avail_k sec dig rfl hg).1
  have hor_full := eval_reads_eq_oracle H (attemptCode21 (withCoins50 s pc) k.val [(dig, sec.nonce)])
  simp only [attemptCode21, eval_bind, record_eval, eval, List.append_nil] at hor_full ⊢
  rw [hpre_reads] at hor_full ⊢
  generalize (eval H (afterPrelude614m _ _ _ _ _ _ _ _ _ _)) = q at hor_full ⊢
  unfold finishAttempt21 prefixRun7
  dsimp only
  have hrecv : received ((((ExtraFrame.statement s.publicInput.pubBytes).address, dig) ::
      ((ExtraFrame.precommit s.publicInput.pubBytes s.variant dig sec.nonce).address,
        H (ExtraFrame.precommit s.publicInput.pubBytes s.variant dig sec.nonce).address) :: []) ++ q.1)
      (ExtraFrame.statement s.publicInput.pubBytes).address = dig :=
    received_eq_of_mem_of_oracle H _ (ExtraFrame.statement s.publicInput.pubBytes).address
      (List.mem_append_left _ List.mem_cons_self) hor_full
  have hout := (preludeCode_refused_mem _ ⟨s.publicInput, s.variant⟩ (s.data k.val).witness
    (coinsOf50 pc k) (s.data k.val).encoder avail_k sec dig hrecv hg).2
  have hout' : (eval (received ((((ExtraFrame.statement s.publicInput.pubBytes).address, dig) ::
      ((ExtraFrame.precommit s.publicInput.pubBytes s.variant dig sec.nonce).address,
        H (ExtraFrame.precommit s.publicInput.pubBytes s.variant dig sec.nonce).address) :: []) ++ q.1))
    (preludeCode ⟨(withCoins50 s pc).publicInput, (attemptData7 (backbone21 (withCoins50 s pc)).data k.val [(dig, sec.nonce)]).variant⟩
      (attemptData7 (backbone21 (withCoins50 s pc)).data k.val [(dig, sec.nonce)]).witness
      (attemptData7 (backbone21 (withCoins50 s pc)).data k.val [(dig, sec.nonce)]).coins
      (attemptData7 (backbone21 (withCoins50 s pc)).data k.val [(dig, sec.nonce)]).encoder
      (attemptData7 (backbone21 (withCoins50 s pc)).data k.val [(dig, sec.nonce)]).available
      (attemptData7 (backbone21 (withCoins50 s pc)).data k.val [(dig, sec.nonce)]).store)).2.outcome =
      .Rejected .reservation := by
    unfold attemptData7 backbone21
    dsimp only
    rw [hcoins, hav, hwit, henc]
    exact hout
  rw [hout']
  rfl

private theorem modelNonceStore_reserve_of_none (store : Store) (dig nonce : State)
    (h : PVSim.Prelude.reserve dig nonce store = none) :
    modelNonceStore.reserve store (PTOP.R2L.sourceState dig) (PTOP.R2L.sourceState nonce) =
      ok (false, store) := by
  have hm := modelNonceStore_res_agree store dig nonce
  rw [h] at hm
  exact hm

private theorem modelNonceStore_reserve_of_some (store ns : Store) (dig nonce : State)
    (h : PVSim.Prelude.reserve dig nonce store = some ns) :
    modelNonceStore.reserve store (PTOP.R2L.sourceState dig) (PTOP.R2L.sourceState nonce) =
      ok (true, ns) := by
  have hm := modelNonceStore_res_agree store dig nonce
  rw [h] at hm
  exact hm

private theorem modelNonceStore_reserve_mem (dig nonce : State) :
    modelNonceStore.reserve [(dig, nonce)] (PTOP.R2L.sourceState dig) (PTOP.R2L.sourceState nonce) =
      ok (false, [(dig, nonce)]) :=
  modelNonceStore_reserve_of_none [(dig, nonce)] dig nonce (reserve_self_eq_none dig nonce)

private theorem modelNonceStore_reserve_nil (dig nonce : State) :
    modelNonceStore.reserve [] (PTOP.R2L.sourceState dig) (PTOP.R2L.sourceState nonce) =
      ok (true, [(dig, nonce)]) :=
  modelNonceStore_reserve_of_some [] [(dig, nonce)] dig nonce (reserve_nil_eq_some dig nonce)

section CoreEq
attribute [local irreducible] PVSim.Prelude.reserve PTOP.R2L.Repair.modelNonceStore

/-- Abstract core per-call equality (no concrete field/row unfolding): works for ANY
`s : CallInputs21 C D`, ANY `StoreTotal` store `stStore : StateOnlyMaskNonceStore S`, and ANY
`avail : Fin 8 → Fin 16 → Bool`. -/
theorem emittedRetryReplyAndStoreGen_eq_modelStore_core {C D S : Type}
    (s : CallInputs21 C D) (dec : PublicChallenges7 → Bool)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (stStore : StateOnlyMaskNonceStore S) (htot : StoreTotal stStore)
    (chk : prover.AttemptCheck Unit)
    (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 payment compiled)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (avail : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (hattModel : AttemptOutcomeTarget s modelNonceStore chk dec
      (I3.publicOf32 payment compiled) compiled
      avail (Asm.tapeSecret wrap32 avail failure)
      PTOP.R2L.S8.compactPayloadFn realFatal)
    (hvar : s.variant = 2)
    (hpub : s.publicInput = Compile.sourcePublic (I3.publicOf32 payment compiled))
    (havail : ∀ k : Fin 8, (s.data k.val).available = avail k)
    (hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 payment compiled)) = true)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    emittedRetryReplyAndStoreGen stStore chk
      (I3.publicOf32 payment compiled) compiled avail failure x H pc store =
    let sModel := { s with publicCheck := dec }
    let z := honestCallStore21 sModel htot.step avail H pc store
    (outcomeWireReply (payloadSerializer compactProofVecOfPublication) x pc z.1, z.2) := by
  have hprov := publication_provider_step_outcome platform avail failure wrap32 wrap64 row32 row64
  let sModel : CallInputs21 C D := { s with publicCheck := dec }
  have hpre : publicPrecheck21 (withCoins50 sModel pc) = true := by
    unfold publicPrecheck21
    simp only [withCoins50, sModel, hvar, hpub, hwf, decide_true, Bool.and_self]
  have hloop : ∀ (fuel k : Nat) (st : S) (p : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState),
      k + fuel = 8 →
      Asm.ProviderReady p pc k →
      ∃ p',
        retrySpec
          (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            (Asm.callEntropy avail failure)).attempt_secrets
          (prover.prove_masked_attempt_timed_with_digest Asm.oracleDigest stStore chk
            (I3.publicOf32 payment compiled) compiled transport.Variant.S2 H)
          fuel (count k) st p () =
        let res := callStore21 sModel htot.step avail H pc fuel k st
        ok (match res.1 with
            | .published k' pubVal =>
                .Ok { proof := compactProofVecOfPublication pubVal,
                      audit := (PTOP.R2L.S8.compactPayloadFn k' pubVal).2,
                      attempts := count (k' + 1) }
            | .exhausted => .Err .AttemptsExhausted
            | .invalidPublic => .Err .Semantic
            | .invalidVariant => .Err .Semantic
            | .terminal why => .Err (realFatal why),
          res.2, p', ()) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k st p _ _
      exact ⟨p, by simp [retrySpec, callStore21]⟩
    | succ fuel ih =>
      intro k st p hk hready
      have hklt : k < 8 := by omega
      let kf : Fin 8 := ⟨k, hklt⟩
      cases hg : getSecrets (coinsOf50 pc kf) (avail kf) with
      | error b =>
        obtain ⟨p₁, hp₁⟩ := hprov.err_step pc kf p b hready hg
        refine ⟨p₁, ?_⟩
        dsimp only [kf] at hp₁ hg
        simp only [retrySpec, hp₁, bind_ok, callStore21, hklt, ↓reduceDIte, hg]
        cases b <;> simp [realFatal_os, realFatal_zero]
      | ok sec =>
        obtain ⟨p₁, hp₁, hready₁⟩ := hprov.ok_step pc kf p sec hready hg
        dsimp only [kf] at hp₁ hready₁
        have hg' : getSecrets (coinsOf50 pc ⟨k, hklt⟩) (avail ⟨k, hklt⟩) = .ok sec := hg
        have hsec_nonce : sec.nonce = (publicCoins pc k).1 := by
          have hn := getSecrets_nonce_eq (coinsOf50 pc kf) (avail kf) sec hg
          simpa [publicCoins, Nat.mod_eq_of_lt hklt, kf] using hn
        have hts_nonce : (Asm.tapeSecret wrap32 avail failure pc k).mask_nonce = PTOP.R2L.sourceState sec.nonce := by
          rw [tapeSecret_mask_nonce wrap32 avail failure pc k hklt, hsec_nonce]; rfl
        let dig := answer H (ExtraFrame.statement
          (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)
        have hdig_sModel : answer H (ExtraFrame.statement sModel.publicInput.pubBytes) = dig := by
          simp only [sModel, hpub, dig]
        have hstS : stStore.reserve st (PTOP.R2L.sourceState dig) (PTOP.R2L.sourceState sec.nonce) =
            ok (htot.step st dig sec.nonce) := htot.spec st dig sec.nonce
        cases hstep : htot.step st dig sec.nonce with
        | mk b st' =>
          rw [hstep] at hstS
          have hod : Asm.oracleDigest = PTOP.R2L.oracleDigest := rfl
          cases b with
          | false =>
            have hstT := modelNonceStore_reserve_mem dig sec.nonce
            have htrans : prover.prove_masked_attempt_timed_with_digest Asm.oracleDigest stStore
                chk (I3.publicOf32 payment compiled) compiled .S2 H
                (Asm.tapeSecret wrap32 avail failure pc k) st () =
              attemptStoreMap (fun _ => st')
                (prover.prove_masked_attempt_timed_with_digest Asm.oracleDigest modelNonceStore
                  chk (I3.publicOf32 payment compiled) compiled .S2 H
                  (Asm.tapeSecret wrap32 avail failure pc k) [(dig, sec.nonce)] ()) := by
              rw [hod]
              exact prove_masked_attempt_timed_same_bool chk
                stStore modelNonceStore payment compiled platform returned
                H (Asm.tapeSecret wrap32 avail failure pc k) sec.nonce hts_nonce
                st st' [(dig, sec.nonce)] [(dig, sec.nonce)] false () hstS hstT
            have hm_att := hattModel pc H [(dig, sec.nonce)] kf sec hg
            dsimp only [kf] at hm_att
            have hres_out : (eval H (attemptCode21 (withCoins50 sModel pc) k [(dig, sec.nonce)])).2.outcome =
                .terminal .reservation := by
              have h_av : (sModel.data kf.val).available = avail kf := havail kf
              have ha := attemptCode21_refused_store_mem sModel pc H kf (avail kf) sec h_av hg
              simpa only [hdig_sModel] using ha
            rw [hm_att] at htrans
            change _ = attemptStoreMap (fun _ => st')
              (attemptEncoding PTOP.R2L.S8.compactPayloadFn realFatal k
                (eval H (attemptCode21 (withCoins50 sModel pc) k [(dig, sec.nonce)])).2) at htrans
            rw [attemptEncoding, hres_out] at htrans
            simp only [attemptOutcomeCode, attemptStoreMap, bind_ok] at htrans
            refine ⟨p₁, ?_⟩
            have hnr : realFatal .reservation ≠ .Rejected := realFatal_ne_rejected .reservation
            simp [retrySpec, hp₁, htrans, hnr, callStore21, hklt, hg', hdig_sModel, hstep]
          | true =>
            have hstT := modelNonceStore_reserve_nil dig sec.nonce
            have htrans : prover.prove_masked_attempt_timed_with_digest Asm.oracleDigest stStore
                chk (I3.publicOf32 payment compiled) compiled .S2 H
                (Asm.tapeSecret wrap32 avail failure pc k) st () =
              attemptStoreMap (fun _ => st')
                (prover.prove_masked_attempt_timed_with_digest Asm.oracleDigest modelNonceStore
                  chk (I3.publicOf32 payment compiled) compiled .S2 H
                  (Asm.tapeSecret wrap32 avail failure pc k) [] ()) := by
              rw [hod]
              exact prove_masked_attempt_timed_same_bool chk
                stStore modelNonceStore payment compiled platform returned
                H (Asm.tapeSecret wrap32 avail failure pc k) sec.nonce hts_nonce
                st st' [] [(dig, sec.nonce)] true () hstS hstT
            have hm_att := hattModel pc H [] kf sec hg
            dsimp only [kf] at hm_att
            rw [hm_att] at htrans
            change _ = attemptStoreMap (fun _ => st')
              (attemptEncoding PTOP.R2L.S8.compactPayloadFn realFatal k
                (eval H (attemptCode21 (withCoins50 sModel pc) k [])).2) at htrans
            rw [attemptEncoding] at htrans
            simp only [attemptStoreMap, bind_ok] at htrans
            cases ho : (eval H (attemptCode21 (withCoins50 sModel pc) k [])).2.outcome with
            | published pubVal =>
              rw [ho] at htrans
              simp only [attemptOutcomeCode] at htrans
              refine ⟨p₁, ?_⟩
              simp [retrySpec, hp₁, htrans, callStore21, hklt, hg', hdig_sModel, hstep, ho,
                PTOP.R2L.S8.compactPayloadFn, PTOP.R2L.S8.compactPayload, count]
            | terminal why =>
              rw [ho] at htrans
              simp only [attemptOutcomeCode] at htrans
              refine ⟨p₁, ?_⟩
              have hnr : realFatal why ≠ .Rejected := realFatal_ne_rejected why
              simp [retrySpec, hp₁, htrans, hnr, callStore21, hklt, hg', hdig_sModel, hstep, ho]
            | refused reason =>
              rw [ho] at htrans
              simp only [attemptOutcomeCode] at htrans
              obtain ⟨p', hp'⟩ := ih (k + 1) st' p₁ (by omega) hready₁
              refine ⟨p', ?_⟩
              simp [retrySpec, hp₁, htrans, callStore21, hklt, hg', hdig_sModel, hstep, ho]
              simpa [count] using hp'
  obtain ⟨p', hp'⟩ := hloop 8 0 store (Asm.initPublicationSecrets pc) rfl (Asm.initPublicationSecrets_ready pc)
  unfold emittedRetryReplyAndStoreGen
  rw [retrying_eq Asm.oracleDigest _ stStore chk
    (I3.publicOf32 payment compiled) compiled .S2 H store (Asm.initPublicationSecrets pc) () platform]
  simp only [↓reduceIte]
  have hc0 : (0#usize : Usize) = count 0 := rfl
  rw [hc0, hp', extractOk_ok]
  dsimp only [honestCallStore21]
  rw [hpre]
  simp only [↓reduceIte]
  cases ho : (callStore21 sModel htot.step avail H pc 8 0 store).1 with
  | published k' pubVal =>
    have hk' : k' < 8 := callStore21_published_lt sModel htot.step avail H pc 8 0 store k' pubVal rfl ho
    have hcv : (Asm.count (k' + 1)).val = k' + 1 := count_val platform (k' + 1) (by omega)
    have hsub : (Asm.count (k' + 1)).val - 1 = k' := by omega
    simp only [outcomeWireReply, ManySpend2.AspisPublication.wire, payloadSerializer, hsub]
    rfl
  | exhausted => simp only [outcomeWireReply]; rfl
  | invalidPublic => simp only [outcomeWireReply]; rfl
  | invalidVariant => simp only [outcomeWireReply]; rfl
  | terminal why => simp only [outcomeWireReply]; rfl

/-- **Generalized Per-Call Equality (`emittedRetryReplyAndStoreGen` = `honestCallStore21`)**
instantiated on a compiled payment `c` with `nonDegenerateCheckInst` (NO `hres_agree`!). -/
theorem emittedRetryReplyAndStoreGen_eq_modelStore {S : Type}
    (c : CompiledPayment)
    (stStore : StateOnlyMaskNonceStore S)
    (htot : StoreTotal stStore)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)) = true)
    (avail : Fin 8 → Fin 16 → Bool)
    (havail : ∀ k : Fin 8, (c.effects.data k.val).available = avail k)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      (I3.publicOf32 c.payment c.compiled) c.compiled avail failure x H pc store =
    let sModel := { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    let z := honestCallStore21 sModel htot.step avail H pc store
    (outcomeWireReply (payloadSerializer compactProofVecOfPublication) x pc z.1, z.2) := by
  have hattModel : AttemptOutcomeTarget (rowOf c realModelGuard4) modelNonceStore
      PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
      (I3.publicOf32 c.payment c.compiled) c.compiled
      avail (Asm.tapeSecret wrap32 avail failure)
      PTOP.R2L.S8.compactPayloadFn realFatal := by
    have h := attempt_outcome_target_quick_allSlots c modelNonceStore
      platform mapRow contents_exact reserve72
      hco htz hrange hpair sortTotal sortAdopted
      dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
      hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
      wrap32 row32 hasref32 modelNonceStore_res_agree
      hAlloc57 halloc havail8 haw hae returned htg failure
    have hav_fun : (fun k : Fin 8 => (c.effects.data k.val).available) = avail := funext havail
    simpa only [hav_fun] using h
  exact emittedRetryReplyAndStoreGen_eq_modelStore_core (rowOf c realModelGuard4)
    realModelNonDegenerateCheck c.payment c.compiled stStore htot
    PTOP.R2L.Asm3.nonDegenerateCheckInst platform returned
    wrap32 wrap64 row32 row64 avail failure hattModel
    (rowOf_variant c realModelGuard4) (rowOf_publicInput c realModelGuard4)
    (fun k => (rowOf_available c realModelGuard4 k.val).trans (havail k)) hwf x H pc store

end CoreEq

/-! ## 3. Fresh-Nonce Wire Equivalence with `modelNonceStore` & `honestCallGuarded21` -/

/-- Set of the 8 attempt nonces drawn by `pc : PC50`. -/
def batchNonces (pc : PC50) : Finset State :=
  Finset.univ.image (fun k : Fin 8 => (publicCoins pc k.val).1)

/-- `pc : PC50` has 8 pairwise distinct nonces, all disjoint from `B : Finset State`. -/
def BatchFresh (B : Finset State) (pc : PC50) : Prop :=
  (∀ k : Fin 8, (publicCoins pc k.val).1 ∉ B) ∧
  (∀ k1 k2 : Fin 8, k1 ≠ k2 → (publicCoins pc k1.val).1 ≠ (publicCoins pc k2.val).1)

/-- `modelNonceStore` satisfies `StoreTotal` and `WalletStoreContract ... pairStoreSeen true`. -/
def modelNonceStore_total : StoreTotal modelNonceStore where
  step := fun s d n =>
    match reserve d n s with
    | none => (false, s)
    | some ns => (true, ns)
  spec := by
    intro s d n
    have hm := modelNonceStore_res_agree s d n
    change modelNonceStore.reserve s (PTOP.R2L.sourceState d) (PTOP.R2L.sourceState n) = _
    cases hr : reserve d n s <;> simpa [hr] using hm

def modelNonceStore_contract : WalletStoreContract modelNonceStore pairStoreSeen true where
  total := modelNonceStore_total
  fresh_step := by
    intro s d n hfresh
    dsimp only [modelNonceStore_total]
    have hnot : ¬ ∃ old ∈ s, old.2 = n := by
      rintro ⟨old, hold, rfl⟩
      exact hfresh (List.mem_toFinset.mpr (List.mem_map.mpr ⟨old, hold, rfl⟩))
    simp [reserve, hnot]
  seen_mono := by
    intro s d n x hx
    dsimp only [modelNonceStore_total] at hx
    cases hr : reserve d n s with
    | none =>
      rw [hr] at hx
      exact Finset.mem_insert_of_mem hx
    | some ns =>
      rw [hr] at hx
      unfold reserve at hr
      split at hr
      · cases hr
      · cases hr
        simp only [pairStoreSeen, List.map_append, List.map_cons, List.map_nil,
          List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        rcases hx with hx | rfl
        · exact Finset.mem_insert_of_mem hx
        · exact Finset.mem_insert_self _ _

/-- **Fresh-nonce agreement between ANY two `WalletStoreContract ... true` stores**. -/
theorem honestCallStore21_eq_of_fresh_true {C D S1 S2 : Type}
    (s : CallInputs21 C D)
    (stStore1 : StateOnlyMaskNonceStore S1) (seen1 : S1 → Finset State)
    (wc1 : WalletStoreContract stStore1 seen1 true)
    (stStore2 : StateOnlyMaskNonceStore S2) (seen2 : S2 → Finset State)
    (wc2 : WalletStoreContract stStore2 seen2 true)
    (avail : Fin 8 → Fin 16 → Bool) (H : Hash) (pc : PC50)
    (st1 : S1) (st2 : S2)
    (hfresh : BatchFresh (seen1 st1 ∪ seen2 st2) pc) :
    let z1 := honestCallStore21 s wc1.total.step avail H pc st1
    let z2 := honestCallStore21 s wc2.total.step avail H pc st2
    z1.1 = z2.1 ∧
    seen1 z1.2 ⊆ seen1 st1 ∪ batchNonces pc ∧
    seen2 z2.2 ⊆ seen2 st2 ∪ batchNonces pc := by
  have hloop : ∀ (fuel k : Nat) (s1 : S1) (s2 : S2),
      k + fuel = 8 →
      (∀ j : Fin 8, k ≤ j.val → (publicCoins pc j.val).1 ∉ seen1 s1) →
      (∀ j : Fin 8, k ≤ j.val → (publicCoins pc j.val).1 ∉ seen2 s2) →
      seen1 s1 ⊆ seen1 st1 ∪ batchNonces pc →
      seen2 s2 ⊆ seen2 st2 ∪ batchNonces pc →
      let r1 := callStore21 s wc1.total.step avail H pc fuel k s1
      let r2 := callStore21 s wc2.total.step avail H pc fuel k s2
      r1.1 = r2.1 ∧
      seen1 r1.2 ⊆ seen1 st1 ∪ batchNonces pc ∧
      seen2 r2.2 ⊆ seen2 st2 ∪ batchNonces pc := by
    intro fuel
    induction fuel with
    | zero => intro k s1 s2 _ _ _ h1 h2; exact ⟨rfl, h1, h2⟩
    | succ fuel ih =>
      intro k s1 s2 hk hf1 hf2 hsub1 hsub2
      have hklt : k < 8 := by omega
      let kf : Fin 8 := ⟨k, hklt⟩
      simp only [callStore21, hklt, ↓reduceDIte]
      cases hg : getSecrets (coinsOf50 pc kf) (avail kf) with
      | error os => exact ⟨rfl, hsub1, hsub2⟩
      | ok sec =>
        have hsec_n : sec.nonce = (publicCoins pc k).1 := by
          have hn := getSecrets_nonce_eq _ _ _ hg
          simpa [publicCoins, Nat.mod_eq_of_lt hklt, kf] using hn
        have hn1 : sec.nonce ∉ seen1 s1 := by rw [hsec_n]; exact hf1 kf le_rfl
        have hn2 : sec.nonce ∉ seen2 s2 := by rw [hsec_n]; exact hf2 kf le_rfl
        have ht1 : (wc1.total.step s1 (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).1 = true :=
          wc1.fresh_step s1 _ sec.nonce hn1
        have ht2 : (wc2.total.step s2 (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).1 = true :=
          wc2.fresh_step s2 _ sec.nonce hn2
        simp only [ht1, ht2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hn_mem : sec.nonce ∈ batchNonces pc := by
          rw [hsec_n]; exact Finset.mem_image.mpr ⟨kf, Finset.mem_univ _, rfl⟩
        have hsub1' : seen1 (wc1.total.step s1 (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).2 ⊆
            seen1 st1 ∪ batchNonces pc :=
          (wc1.seen_mono s1 (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).trans fun y hy =>
            (Finset.mem_insert.mp hy).elim (fun h => h ▸ Finset.mem_union_right _ hn_mem) (fun h => hsub1 h)
        have hsub2' : seen2 (wc2.total.step s2 (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).2 ⊆
            seen2 st2 ∪ batchNonces pc :=
          (wc2.seen_mono s2 (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).trans fun y hy =>
            (Finset.mem_insert.mp hy).elim (fun h => h ▸ Finset.mem_union_right _ hn_mem) (fun h => hsub2 h)
        cases (eval H (attemptCode21 (withCoins50 s pc) k [])).2.outcome with
        | published p => exact ⟨rfl, hsub1', hsub2'⟩
        | terminal why => exact ⟨rfl, hsub1', hsub2'⟩
        | refused _ =>
          apply ih (k + 1) _ _ (by omega)
          · intro j hj hm
            rcases Finset.mem_insert.mp (wc1.seen_mono s1 _ sec.nonce hm) with heq | hm'
            · exact hfresh.2 j kf (by intro h; subst h; dsimp only [kf] at hj; omega) (heq.trans hsec_n)
            · exact hf1 j (by omega) hm'
          · intro j hj hm
            rcases Finset.mem_insert.mp (wc2.seen_mono s2 _ sec.nonce hm) with heq | hm'
            · exact hfresh.2 j kf (by intro h; subst h; dsimp only [kf] at hj; omega) (heq.trans hsec_n)
            · exact hf2 j (by omega) hm'
          · exact hsub1'
          · exact hsub2'
  dsimp only [honestCallStore21]
  split
  · exact hloop 8 0 st1 st2 rfl
      (fun j _ hm => hfresh.1 j (Finset.mem_union_left _ hm))
      (fun j _ hm => hfresh.1 j (Finset.mem_union_right _ hm))
      Finset.subset_union_left Finset.subset_union_left
  · exact ⟨rfl, Finset.subset_union_left, Finset.subset_union_left⟩

/-- **Fresh-nonce wire equivalence for `ioOk = false` (I/O refusal regime)**. -/
theorem honestCallStore21_fresh_false {C D S : Type}
    (s : CallInputs21 C D)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (wc : WalletStoreContract stStore seen false)
    (avail : Fin 8 → Fin 16 → Bool) (serialize : Serializer8)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (st : S)
    (hfresh : BatchFresh (seen st) pc) :
    let z := honestCallStore21 s wc.total.step avail H pc st
    outcomeWireReply serialize x pc z.1 = none ∧
    seen z.2 ⊆ seen st ∪ batchNonces pc := by
  dsimp only [honestCallStore21]
  split
  · simp only [callStore21, show (0 : Nat) < 8 by decide, ↓reduceDIte]
    cases hg : getSecrets (coinsOf50 pc ⟨0, by decide⟩) (avail ⟨0, by decide⟩) with
    | error os => exact ⟨rfl, Finset.subset_union_left⟩
    | ok sec =>
      have hsec_n : sec.nonce = (publicCoins pc 0).1 := by
        have hn := getSecrets_nonce_eq _ _ _ hg
        simpa [publicCoins] using hn
      have hn_fr : sec.nonce ∉ seen st := by rw [hsec_n]; exact hfresh.1 ⟨0, by decide⟩
      have hf0 : (wc.total.step st (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).1 = false :=
        wc.fresh_step st _ sec.nonce hn_fr
      simp only [hf0, Bool.not_false, ↓reduceIte]
      refine ⟨rfl, (wc.seen_mono st _ sec.nonce).trans fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · apply Finset.mem_union_right
        rw [hsec_n]
        exact Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_union_left _ hy'
  · unfold precheckFailure21
    split <;> exact ⟨rfl, Finset.subset_union_left⟩

/-- When `avail ⟨0, _⟩ = fun _ => false` (call-level OS-RNG outage at attempt 0),
`honestCallStore21` returns wire reply `none` and leaves `store` completely unchanged. -/
theorem honestCallStore21_avail0_false {C D S : Type}
    (s : CallInputs21 C D) (step : S → State → State → Bool × S)
    (avail : Fin 8 → Fin 16 → Bool) (hav0 : avail ⟨0, by decide⟩ = fun _ => false)
    (serialize : Serializer8) (x : AspisRR.Public) (H : Hash) (pc : PC50) (st : S) :
    let z := honestCallStore21 s step avail H pc st
    outcomeWireReply serialize x pc z.1 = none ∧ z.2 = st := by
  dsimp only [honestCallStore21]
  split
  · simp only [callStore21, show (0 : Nat) < 8 by decide, ↓reduceDIte]
    have h0 : ∃ os, getSecrets (coinsOf50 pc ⟨0, by decide⟩) (avail ⟨0, by decide⟩) = .error os := by
      rw [hav0]
      unfold getSecrets
      split
      · exact ⟨true, by simp [entropy, List.finRange]⟩
      · exact ⟨false, rfl⟩
    obtain ⟨os, hos⟩ := h0
    simp only [hos]
    exact ⟨rfl, trivial⟩
  · unfold precheckFailure21
    split <;> exact ⟨rfl, rfl⟩

#print axioms emittedRetryReplyAndStoreGen_eq_modelStore_core
#print axioms emittedRetryReplyAndStoreGen_eq_modelStore
#print axioms honestCallStore21_eq_of_fresh_true
#print axioms honestCallStore21_fresh_false
#print axioms honestCallStore21_avail0_false

end PTOP.R2L.FixStore
end
