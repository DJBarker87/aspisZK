import R2LAsmStatement

/-! # R2LAsmRetry — Emitted 8-Attempt Retry Loop Against `honestCallGuarded21`

Deliverable 2 of job `gm-r2lasm` (frozen pin `pin-20261202-v2`, format `pin3`).
Proves:
1. `count_val`, `retry_eq`, `retrying_eq` directly against frozen `ProverAspis.Funs`.
2. `retryingProgram` — oracle `Program` mirroring the emitted 8-attempt retry loop with
   an abstract single-attempt oracle program `attProg`.
3. `retryingProgram_eval_value` — `(eval H (retryingProgram ...)).2` equals the exact
   emitted `prover.prove_masked_retrying_from_timed_with_digest`.
4. `retry_full_refinement` & `retrying_full_refinement` — under ONE abstract per-attempt
   interface `SingleAttemptFullInterface` (covering nonce reservation, guard-refused
   attempts, post-oracle public check, equalCirclePoints, terminal errors, persistent store,
   and exhaustion) plus `ProviderStepInterface`, the emitted retry loop produces:
   - the EXACT SAME chronological oracle query trace `(eval H ...).1` as `callCode21` /
     `honestCallGuarded21`,
   - the EXACT SAME persistent store and encoded outcome `(callEncoding payload fatal p')`,
   - exact `TargetEmittedProverEqualsModel` (and `R2LCallModel`-style value refinement).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Asm

open Aeneas Aeneas.Std Result ProverAspis Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-! ### 1. Exact emitted retry-loop equations (`retry_eq`, `retrying_eq`) -/

theorem count_val (platform : I1.PlatformWord64) (n : Nat) (hn : n ≤ 8) :
    (count n).val = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, I2.wrap_add_small platform _ _ (by rw [ih (by omega)]; change n + 1 < 65536; omega)]
    rw [ih (by omega)]
    rfl

/-- Total bounded specification of `prover.retry_attempt`.
Both Aeneas failure/divergence and Rust errors are retained by monadic bind. -/
def retrySpec {S P C : Type}
    (provider : P → Usize → Result ((core.result.Result
      aspis_prover.state_only_entropy.StateOnlyAttemptSecrets verifier.Error) × P))
    (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets → S → C →
      Result ((core.result.Result AttemptValue verifier.Error) × S × C)) :
    Nat → Usize → S → P → C → RetryResult S P C
  | 0, _, ns, p, c => ok (.Err .AttemptsExhausted, ns, p, c)
  | fuel + 1, k, ns, p, c => do
    let (r, p') ← provider p k
    match r with
    | .Err e => ok (.Err e, ns, p', c)
    | .Ok secret =>
      let (r', ns', c') ← attempt secret ns c
      match r' with
      | .Ok (proof, audit) =>
        ok (.Ok ⟨proof, audit, Usize.wrapping_add k 1#usize⟩, ns', p', c')
      | .Err e =>
        if e = .Rejected then
          retrySpec provider attempt fuel (Usize.wrapping_add k 1#usize) ns' p' c'
        else ok (.Err e, ns', p', c')

/-- Full equation for `prover.retry_attempt` at frozen pin `pin3`. -/
theorem retry_eq {H P S C : Type}
    (dg : aspis_core.digest.Digest32 H) (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (chk : prover.AttemptCheck C)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (hash : H)
    (platform : I1.PlatformWord64) (fuel : Nat) :
    ∀ (k : Usize) (ns : S) (p : P) (c : C), k.val + fuel = 8 →
    prover.retry_attempt dg pr st chk pub compiled variant hash ns p k c =
      retrySpec pr.attempt_secrets
        (prover.prove_masked_attempt_timed_with_digest dg st chk pub compiled variant hash)
        fuel k ns p c := by
  induction fuel with
  | zero =>
    intro k ns p c hk
    have hcap : k ≥ prover.ATTEMPT_CAP := by
      rw [show prover.ATTEMPT_CAP = 8#usize from by unfold prover.ATTEMPT_CAP; rfl]
      change k.val ≥ 8
      omega
    rw [prover.retry_attempt.eq_def]
    simp only [hcap, ↓reduceIte, retrySpec]
  | succ n ih =>
    intro k ns p c hk
    have hcap : ¬ k ≥ prover.ATTEMPT_CAP := by
      rw [show prover.ATTEMPT_CAP = 8#usize from by unfold prover.ATTEMPT_CAP; rfl]
      change ¬ k.val ≥ 8
      omega
    have hnext : (Usize.wrapping_add k 1#usize).val + n = 8 := by
      rw [I2.wrap_add_small platform k 1#usize (by change k.val + 1 < 65536; omega)]
      change k.val + 1 + n = 8
      omega
    rw [prover.retry_attempt.eq_def]
    simp only [hcap, ↓reduceIte, retrySpec]
    apply congrArg (fun cont => Aeneas.Std.bind (pr.attempt_secrets p k) cont)
    funext x
    rcases x with ⟨r, p'⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
    | Ok secret =>
      try dsimp! only
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply congrArg (fun cont => Aeneas.Std.bind
        (prover.prove_masked_attempt_timed_with_digest dg st chk pub compiled variant hash secret ns c) cont)
      funext x
      rcases x with ⟨r, ns', c'⟩
      cases r with
      | Ok pair => cases pair; simp [lift]
      | Err e => cases e <;> simp [lift, ih _ _ _ _ hnext]

/-- Complete generic retrying prover entry including its variant `.S2` guard. -/
theorem retrying_eq {H P S C : Type}
    (dg : aspis_core.digest.Digest32 H) (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (chk : prover.AttemptCheck C)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (hash : H) (ns : S) (p : P) (c : C)
    (platform : I1.PlatformWord64) :
    prover.prove_masked_retrying_from_timed_with_digest dg pr st chk pub compiled variant hash ns p c =
      if variant = .S2 then
        retrySpec pr.attempt_secrets
          (prover.prove_masked_attempt_timed_with_digest dg st chk pub compiled variant hash)
          8 0#usize ns p c
      else ok (.Err .Semantic, ns, p, c) := by
  cases variant <;>
    simp [prover.prove_masked_retrying_from_timed_with_digest,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      transport.Variant.Insts.CoreCmpPartialEqVariant.eq,
      read_discriminant, transport.Variant.read_discriminant,
      retry_eq dg pr st chk pub compiled _ hash platform 8 0#usize ns p c (by rfl)]

/-! ### 2. Oracle-query-tracking retry program & ONE abstract per-attempt interface -/

abbrev AttemptProgResult :=
  Result ((core.result.Result AttemptValue verifier.Error) × Store × prover.NonDegenerateCheck)

/-- ONE abstract per-attempt interface (query trace + emitted execution + model encoding).
Given an attempt oracle program `attProg`, for every `pc : PC50`, oracle `H : Hash`,
persistent `store : Store`, and attempt index `k < 8`:
1. `exec_eq`: evaluating `attProg secret store` on `H` produces the exact emitted
   `prover.prove_masked_attempt_timed_with_digest` return value.
2. `reads_eq`: the chronological oracle query trace `(eval H (attProg secret store)).1`
   equals `(eval H (attemptCode21 (withCoins50 s pc) k store)).1`.
3. `outcome_eq`: the evaluated result `(eval H (attProg secret store)).2` equals
   `attemptEncoding payload fatal k (eval H (attemptCode21 (withCoins50 s pc) k store)).2`. -/
structure SingleAttemptFullInterface {C D : Type}
    (s : CallInputs21 C D)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (secret : PC50 → Nat → aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (attProg : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets → Store →
      Program Bytes State AttemptProgResult) : Prop where
  exec_eq : ∀ (pc : PC50) (H : Hash) (store : Store) (k : Nat), k < 8 →
    (eval H (attProg (secret pc k) store)).2 =
      prover.prove_masked_attempt_timed_with_digest oracleDigest st
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled transport.Variant.S2 H (secret pc k) store ()
  reads_eq : ∀ (pc : PC50) (H : Hash) (store : Store) (k : Nat), k < 8 →
    (eval H (attProg (secret pc k) store)).1 =
      (eval H (attemptCode21 (withCoins50 s pc) k store)).1
  outcome_eq : ∀ (pc : PC50) (H : Hash) (store : Store) (k : Nat), k < 8 →
    (eval H (attProg (secret pc k) store)).2 =
      attemptEncoding payload fatal k
        (eval H (attemptCode21 (withCoins50 s pc) k store)).2

/-- Representation-independent lift of an `Aeneas.Std.Result` into `Program`:
when `r = ok a`, runs `f a`; otherwise halts with the exact non-`ok` result (via `bind`). -/
def liftResultProg {α β : Type} (r : Result α) (f : α → Program Bytes State (Result β)) :
    Program Bytes State (Result β) :=
  if h : ∃ a, r = ok a then f (Classical.choose h)
  else .done (Aeneas.Std.bind r (fun _ => .div))

theorem liftResultProg_ok {α β : Type} (a : α) (f : α → Program Bytes State (Result β)) :
    liftResultProg (ok a) f = f a := by
  have hex : ∃ x, ok a = ok x := ⟨a, rfl⟩
  simp only [liftResultProg, hex, ↓reduceDIte]
  have heq : Classical.choose hex = a := Result.ok_injective (Classical.choose_spec hex).symm
  rw [heq]

/-- Oracle `Program` executing the emitted 8-attempt retry loop with `attProg` as the
single-attempt oracle program. -/
def retryProgram {P : Type}
    (provider : P → Usize → Result ((core.result.Result
      aspis_prover.state_only_entropy.StateOnlyAttemptSecrets verifier.Error) × P))
    (attProg : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets → Store →
      Program Bytes State AttemptProgResult) :
    Nat → Usize → Store → P → Program Bytes State (RetryResult Store P prover.NonDegenerateCheck)
  | 0, _, store, p => .done (ok (.Err .AttemptsExhausted, store, p, ()))
  | fuel + 1, k, store, p =>
    liftResultProg (provider p k) fun (r, p') =>
      match r with
      | .Err e => .done (ok (.Err e, store, p', ()))
      | .Ok sec =>
        AspisV8R19.OracleProgramOps.bind (attProg sec store) fun res =>
          liftResultProg res fun (r', ns', _) =>
            match r' with
            | .Ok (proof, audit) =>
              .done (ok (.Ok ⟨proof, audit, Usize.wrapping_add k 1#usize⟩, ns', p', ()))
            | .Err e =>
              if e = .Rejected then
                retryProgram provider attProg fuel (Usize.wrapping_add k 1#usize) ns' p'
              else .done (ok (.Err e, ns', p', ()))

/-- Full retry-loop refinement (BOTH ordered oracle query trace AND persistent store +
outcome) against `callCode21 (withCoins50 s pc) fuel k store`, parameterized by ONE
abstract per-attempt interface `SingleAttemptFullInterface` and `ProviderStepInterface`. -/
theorem retry_full_refinement {C D P : Type}
    (s : CallInputs21 C D)
    (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (Ready : PC50 → Nat → P → Prop)
    (secret : PC50 → Nat → aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (attProg : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets → Store →
      Program Bytes State AttemptProgResult)
    (prov : ProviderStepInterface s pr Ready secret fatal)
    (att : SingleAttemptFullInterface s st pub compiled secret payload fatal attProg)
    (fatalNotRejected : ∀ why, fatal why ≠ verifier.Error.Rejected)
    (pc : PC50) (H : Hash) (fuel : Nat) :
    ∀ (k : Nat) (store : Store) (p : P),
    k + fuel = 8 → Ready pc k p →
    ∃ p' : P,
      (eval H (retryProgram pr.attempt_secrets attProg fuel (count k) store p)).1 =
        (eval H (callCode21 (withCoins50 s pc) fuel k store)).1 ∧
      (eval H (retryProgram pr.attempt_secrets attProg fuel (count k) store p)).2 =
        callEncoding payload fatal p'
          (eval H (callCode21 (withCoins50 s pc) fuel k store)).2 ∧
      (eval H (retryProgram pr.attempt_secrets attProg fuel (count k) store p)).2 =
        retrySpec pr.attempt_secrets
          (prover.prove_masked_attempt_timed_with_digest oracleDigest st
            prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
            pub compiled transport.Variant.S2 H)
          fuel (count k) store p () := by
  induction fuel with
  | zero =>
    intro k store p _ _
    refine ⟨p, ?_, ?_, ?_⟩
    · simp [retryProgram, callCode21, eval]
    · simp [retryProgram, callCode21, callEncoding, callOutcomeCode, eval]
    · rfl
  | succ n ih =>
    intro k store p hsum hready
    have hk : k < 8 := by omega
    obtain ⟨p1, hp_ok | hp_err⟩ := prov.step pc k hk p hready
    · -- Provider returned .Ok (secret pc k) with Ready pc (k+1) p1
      rcases hp_ok with ⟨hprov, hready1⟩
      have hreads := att.reads_eq pc H store k hk
      have hout := att.outcome_eq pc H store k hk
      have hexec := att.exec_eq pc H store k hk
      change (eval H (attProg (secret pc k) store)).1 =
        (attemptAnswers21 H (withCoins50 s pc) k store).1 at hreads
      change (eval H (attProg (secret pc k) store)).2 =
        attemptEncoding payload fatal k (attemptAnswers21 H (withCoins50 s pc) k store).2 at hout
      rw [callCode_eval21, callAnswers21.eq_def]
      dsimp only
      generalize hans : attemptAnswers21 H (withCoins50 s pc) k store = ans at hreads hout ⊢
      rcases ans with ⟨reads, ns, outcome⟩
      have hexec' : prover.prove_masked_attempt_timed_with_digest oracleDigest st
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          pub compiled transport.Variant.S2 H (secret pc k) store () =
          ok (attemptOutcomeCode payload fatal k outcome, ns, ()) := by
        rw [← hexec, hout]; rfl
      cases outcome with
      | refused why =>
        obtain ⟨p', htail_r, htail_v, htail_e⟩ := ih (k + 1) ns p1 (by omega) hready1
        refine ⟨p', ?_, ?_, ?_⟩
        · simp only [retryProgram, hprov, liftResultProg_ok, eval_bind, hreads, hout,
            attemptEncoding, attemptOutcomeCode, ↓reduceIte]
          change reads ++ (eval H (retryProgram pr.attempt_secrets attProg n (count (k + 1)) ns p1)).1 =
            reads ++ (callAnswers21 H (withCoins50 s pc) n (k + 1) ns).1
          rw [htail_r, callCode_eval21]
        · simp only [retryProgram, hprov, liftResultProg_ok, eval_bind, hout,
            attemptEncoding, attemptOutcomeCode, ↓reduceIte]
          change (eval H (retryProgram pr.attempt_secrets attProg n (count (k + 1)) ns p1)).2 =
            callEncoding payload fatal p' (prependAttempt21 k reads ⟨ns, .refused why⟩
              (callAnswers21 H (withCoins50 s pc) n (k + 1) ns).2)
          rw [htail_v, callCode_eval21]
          rfl
        · simp! only [retryProgram, retrySpec, hprov, liftResultProg_ok, eval_bind, hout, hexec',
            attemptEncoding, attemptOutcomeCode, bind_tc_eq, bind_ok, ↓reduceIte]
          exact htail_e
      | terminal why =>
        have hne : fatal why ≠ verifier.Error.Rejected := fatalNotRejected why
        refine ⟨p1, ?_, ?_, ?_⟩
        · simp only [retryProgram, hprov, liftResultProg_ok, eval_bind, hreads, hout,
            attemptEncoding, attemptOutcomeCode, hne, ↓reduceIte, eval, List.append_nil]
        · simp only [retryProgram, hprov, liftResultProg_ok, eval_bind, hout,
            attemptEncoding, attemptOutcomeCode, hne, ↓reduceIte, eval, callEncoding,
            callOutcomeCode, terminalCall21, terminalOutcome21]
        · simp! only [retryProgram, retrySpec, hprov, liftResultProg_ok, eval_bind, hout, hexec',
            attemptEncoding, attemptOutcomeCode, hne, ↓reduceIte, eval, bind_tc_eq, bind_ok]
      | published pubVal =>
        refine ⟨p1, ?_, ?_, ?_⟩
        · simp only [retryProgram, hprov, liftResultProg_ok, eval_bind, hreads, hout,
            attemptEncoding, attemptOutcomeCode, eval, List.append_nil]
        · simp only [retryProgram, hprov, liftResultProg_ok, eval_bind, hout,
            attemptEncoding, attemptOutcomeCode, eval, callEncoding, callOutcomeCode,
            terminalCall21, terminalOutcome21, count]
        · simp! only [retryProgram, retrySpec, hprov, liftResultProg_ok, eval_bind, hout, hexec',
            attemptEncoding, attemptOutcomeCode, eval, bind_tc_eq, bind_ok]
    · -- Provider returned .Err .Entropy (model attempt has 0 reads, unchanged store, terminal why)
      rcases hp_err with ⟨hprov, hmod⟩
      obtain ⟨hreads0, hstore0, why, hout0, hfatal⟩ := hmod H store
      change (attemptAnswers21 H (withCoins50 s pc) k store).1 = [] at hreads0
      change (attemptAnswers21 H (withCoins50 s pc) k store).2.store = store at hstore0
      change (attemptAnswers21 H (withCoins50 s pc) k store).2.outcome = .terminal why at hout0
      rw [callCode_eval21, callAnswers21.eq_def]
      dsimp only
      generalize hans : attemptAnswers21 H (withCoins50 s pc) k store = ans at hreads0 hstore0 hout0 ⊢
      rcases ans with ⟨reads, ns, outcome⟩
      dsimp only at hreads0 hstore0 hout0
      subst hreads0; subst hstore0; subst hout0
      refine ⟨p1, ?_, ?_, ?_⟩
      · simp only [retryProgram, hprov, liftResultProg_ok, eval]
      · simp only [retryProgram, hprov, liftResultProg_ok, eval, callEncoding, callOutcomeCode,
          terminalCall21, terminalOutcome21, hfatal]
      · simp! only [retryProgram, retrySpec, hprov, liftResultProg_ok, eval, bind_tc_eq, bind_ok]

/-- Full retrying prover entry theorem: under `publicPrecheck21 (withCoins50 s pc) = true`,
`SingleAttemptFullInterface`, and `ProviderStepInterface`, the emitted
`prover.prove_masked_retrying_from_timed_with_digest` (with `retryProgram` as its oracle
program) produces the EXACT SAME ordered oracle query trace, persistent store, and
encoded outcome as `honestCallGuarded21 (withCoins50 s pc) store`. -/
theorem retrying_full_refinement {C D P : Type}
    (s : CallInputs21 C D)
    (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (Ready : PC50 → Nat → P → Prop)
    (initProvider : PC50 → P)
    (initReady : ∀ pc, Ready pc 0 (initProvider pc))
    (secret : PC50 → Nat → aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (attProg : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets → Store →
      Program Bytes State AttemptProgResult)
    (platform : I1.PlatformWord64)
    (prov : ProviderStepInterface s pr Ready secret fatal)
    (att : SingleAttemptFullInterface s st pub compiled secret payload fatal attProg)
    (fatalNotRejected : ∀ why, fatal why ≠ verifier.Error.Rejected)
    (precheck : ∀ pc, publicPrecheck21 (withCoins50 s pc) = true)
    (pc : PC50) (H : Hash) (store : Store) :
    ∃ p' : P,
      (eval H (retryProgram pr.attempt_secrets attProg 8 0#usize store (initProvider pc))).1 =
        (eval H (honestCallGuarded21 (withCoins50 s pc) store)).1 ∧
      prover.prove_masked_retrying_from_timed_with_digest oracleDigest pr st
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled transport.Variant.S2 H store (initProvider pc) () =
        callEncoding payload fatal p'
          (eval H (honestCallGuarded21 (withCoins50 s pc) store)).2 := by
  obtain ⟨p', hr, hv, he⟩ := retry_full_refinement s pr st pub compiled Ready secret payload
    fatal attProg prov att fatalNotRejected pc H 8 0 store (initProvider pc) rfl (initReady pc)
  refine ⟨p', ?_, ?_⟩
  · rw [honestCallGuarded_eval21, precheck pc, if_pos rfl, ← callCode_eval21]
    exact hr
  · rw [retrying_eq oracleDigest pr st _ pub compiled .S2 H store (initProvider pc) () platform]
    simp only [↓reduceIte]
    change retrySpec pr.attempt_secrets _ 8 (count 0) store (initProvider pc) () = _
    rw [← he, hv, honestCallGuarded_eval21, precheck pc, if_pos rfl, ← callCode_eval21]

/-- `retrying_full_refinement` immediately discharges `TargetEmittedProverEqualsModel`. -/
theorem target_emitted_prover_of_full {C D P : Type}
    (s : CallInputs21 C D)
    (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (Ready : PC50 → Nat → P → Prop)
    (initProvider : PC50 → P)
    (initReady : ∀ pc, Ready pc 0 (initProvider pc))
    (secret : PC50 → Nat → aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (attProg : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets → Store →
      Program Bytes State AttemptProgResult)
    (platform : I1.PlatformWord64)
    (prov : ProviderStepInterface s pr Ready secret fatal)
    (att : SingleAttemptFullInterface s st pub compiled secret payload fatal attProg)
    (fatalNotRejected : ∀ why, fatal why ≠ verifier.Error.Rejected)
    (precheck : ∀ pc, publicPrecheck21 (withCoins50 s pc) = true) :
    TargetEmittedProverEqualsModel s pr st pub compiled initProvider payload fatal := by
  intro pc H store
  obtain ⟨p', _, hv⟩ := retrying_full_refinement s pr st pub compiled Ready initProvider initReady
    secret payload fatal attProg platform prov att fatalNotRejected precheck pc H store
  refine ⟨p', fun next => ?_⟩
  rw [hv, callEncoding, bind_ok, eval_bind, record_eval]

#print axioms count_val
#print axioms retry_eq
#print axioms retrying_eq
#print axioms liftResultProg_ok
#print axioms retry_full_refinement
#print axioms retrying_full_refinement
#print axioms target_emitted_prover_of_full

end PTOP.R2L.Asm
end
