import R2LAsm2Target
import R2LAsmEntropy

/-! # R2LAsm2Retry — Repaired Retry-Loop Refinement from `AttemptOutcomeTarget` (Post-Audit 24)

Proves directly from `AttemptOutcomeTarget` (no `retryProgram`, no read lists, no
`SingleAttemptFullInterface`):
1. `ProviderStepOutcome`: splits each attempt `k < 8` on `getSecrets (coinsOf50 pc k) (available k)`:
   - `.ok sec`: provider returns `ok (.Ok (secret pc k), p')` and advances `Ready pc (k + 1) p'`.
   - `.error b`: provider returns `ok (.Err .Entropy, p')`, short-circuiting the retry loop
     before `prove_masked_attempt_timed_with_digest` is called, matching `attemptCode21_entropy_error`.
2. `publication_provider_step_outcome`: inhabits `ProviderStepOutcome` for the real emitted
   `PublicationSecrets` provider with `callEntropy available failure` via
   `R2LAsmEntropy.publication_provider_attempt_refines` (sound per Audit 24).
3. `retrying_outcome_refinement` & `emitted_retrying_equals_model`: for every `pc : PC50`,
   `H : Hash`, `store : Store`, `prover.prove_masked_retrying_from_timed_with_digest` equals
   `callEncoding payload fatal p' (eval H (honestCallGuarded21 (withCoins50 { s with publicCheck := dec } pc) store)).2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Asm2

open Aeneas Aeneas.Std Result ProverAspis Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_entropy
open PTOP.R2L.Asm

/-- Provider step contract keyed directly on `getSecrets`:
- When `getSecrets` succeeds (`.ok sec`), `pr.attempt_secrets` yields `.Ok (secret pc k)` and
  preserves `Ready pc (k + 1)`.
- When `getSecrets` fails (`.error b`), `pr.attempt_secrets` yields `.Err .Entropy` (so the
  retry loop exits immediately without invoking `prove_masked_attempt_timed_with_digest`). -/
structure ProviderStepOutcome {P : Type}
    (pr : prover.AttemptSecretsProvider P)
    (Ready : PC50 → Nat → P → Prop)
    (available : Fin 8 → Fin 16 → Bool)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets) : Prop where
  ok_step : ∀ (pc : PC50) (k : Fin 8) (p : P) (sec : Secrets),
    Ready pc k.val p →
    getSecrets (coinsOf50 pc k) (available k) = .ok sec →
    ∃ p', pr.attempt_secrets p (count k.val) = ok (.Ok (secret pc k.val), p') ∧
      Ready pc (k.val + 1) p'
  err_step : ∀ (pc : PC50) (k : Fin 8) (p : P) (b : Bool),
    Ready pc k.val p →
    getSecrets (coinsOf50 pc k) (available k) = .error b →
    ∃ p', pr.attempt_secrets p (count k.val) = ok (.Err .Entropy, p')

/-- The real emitted `PublicationSecrets` provider with `callEntropy available failure`
satisfies `ProviderStepOutcome` via `R2LAsmEntropy.publication_provider_attempt_refines`. -/
theorem publication_provider_step_outcome
    (platform : I1.PlatformWord64)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32)
    (row64 : ZeroizingArrayRow 64#usize wrap64) :
    ProviderStepOutcome
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (callEntropy available failure))
      (fun pc k self => ProviderReady self pc k)
      available
      (tapeSecret wrap32 available failure) := by
  constructor
  · intro pc k self sec hready hok
    rcases hready with ⟨hkeys, hentered, n, hcursor⟩
    have href := publication_provider_attempt_refines platform self pc available failure
      wrap32 wrap64 row32 row64 k n hkeys hentered hcursor
    rcases href with ⟨hstep, hsucc⟩
    dsimp only at hstep hsucc
    have hdet := getSecretsDetailed_result (coinsOf50 pc k) (available k) (failure k)
    cases hd : (getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)).1 with
    | ok sec' =>
      refine ⟨_, ?_, (hsucc sec' hd).1⟩
      have hts : tapeSecret wrap32 available failure pc k.val =
          wrappedSecrets wrap32 (sourceState sec'.nonce) sec'.root sec'.saltSeed := by
        simp [tapeSecret, k.isLt, hd]
      rw [hts]
      simpa [hd, encodeEntropy, providerEntropyResult] using hstep
    | error err =>
      rw [hd] at hdet
      cases err <;> simp [eraseEntropyError] at hdet <;> rw [← hdet] at hok <;> cases hok
  · intro pc k self b hready herr
    rcases hready with ⟨hkeys, hentered, n, hcursor⟩
    have href := publication_provider_attempt_refines platform self pc available failure
      wrap32 wrap64 row32 row64 k n hkeys hentered hcursor
    rcases href with ⟨hstep, _⟩
    have hdet := getSecretsDetailed_result (coinsOf50 pc k) (available k) (failure k)
    cases hd : (getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)).1 with
    | ok sec' =>
      rw [hd] at hdet
      simp [eraseEntropyError] at hdet
      rw [← hdet] at herr
      cases herr
    | error err =>
      cases err with
      | none => exact ⟨_, by simpa [hd, encodeEntropy, providerEntropyResult] using hstep⟩
      | some e => exact ⟨_, by simpa [hd, encodeEntropy, providerEntropyResult] using hstep⟩

/-- Induction on remaining `fuel` (`k + fuel = 8`): `retrySpec` for the emitted attempt function
equals `callEncoding` of `(eval H (callCode21 (withCoins50 { s with publicCheck := dec } pc) fuel k store)).2`.
No `retryProgram`, no read lists. -/
theorem retry_spec_outcome_refinement {C D P : Type}
    (s : CallInputs21 C D)
    (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (Ready : PC50 → Nat → P → Prop)
    (available : Fin 8 → Fin 16 → Bool)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (hprov : ProviderStepOutcome pr Ready available secret)
    (hatt : AttemptOutcomeTarget s st chk dec pub compiled available secret payload fatal)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hfatalNotRejected : ∀ why, fatal why ≠ .Rejected)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy)
    (pc : PC50) (H : Hash) :
    ∀ (fuel k : Nat) (store : Store) (p : P),
      k + fuel = 8 →
      Ready pc k p →
      ∃ p' : P,
        retrySpec pr.attempt_secrets
          (prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
            pub compiled transport.Variant.S2 H)
          fuel (count k) store p () =
        callEncoding payload fatal p'
          (eval H (callCode21 (withCoins50 { s with publicCheck := dec } pc) fuel k store)).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k store p _ _
    exact ⟨p, rfl⟩
  | succ fuel ih =>
    intro k store p hk hready
    have hklt : k < 8 := by omega
    let kf : Fin 8 := ⟨k, hklt⟩
    let s' : CallInputs21 C D := { s with publicCheck := dec }
    cases hg : getSecrets (coinsOf50 pc kf) (available kf) with
    | error b =>
      obtain ⟨p₁, hp₁⟩ := hprov.err_step pc kf p b hready hg
      dsimp only [kf] at hp₁
      have hav' : (s'.data kf.val).available = available kf := havail kf
      have hent := attemptCode21_entropy_error s' pc H store kf available b hav' hg
      dsimp only [kf] at hent
      refine ⟨p₁, ?_⟩
      change retrySpec pr.attempt_secrets
          (prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
            pub compiled transport.Variant.S2 H)
          (fuel + 1) (count k) store p () =
        callEncoding payload fatal p₁
          (eval H (callCode21 (withCoins50 s' pc) (fuel + 1) k store)).2
      rw [callCode_eval21]
      simp only [retrySpec, hp₁, bind_ok, callAnswers21, attemptAnswers21,
        hent.2.2, terminalCall21, terminalOutcome21, callEncoding, callOutcomeCode, hent.2.1]
      cases b <;> simp [hfatalOS, hfatalZero]
    | ok sec =>
      obtain ⟨p₁, hp₁, hready₁⟩ := hprov.ok_step pc kf p sec hready hg
      have hattk := hatt pc H store kf sec hg
      dsimp only [kf] at hp₁ hready₁ hattk
      rw [callCode_eval21]
      cases ho : (eval H (attemptCode21 (withCoins50 s' pc) k store)).2.outcome with
      | published pubVal =>
        refine ⟨p₁, ?_⟩
        change retrySpec pr.attempt_secrets
            (prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
              pub compiled transport.Variant.S2 H)
            (fuel + 1) (count k) store p () =
          callEncoding payload fatal p₁ (callAnswers21 H (withCoins50 s' pc) (fuel + 1) k store).2
        simp [retrySpec, hp₁, hattk, attemptEncoding, attemptOutcomeCode, ho,
          callAnswers21, attemptAnswers21, terminalCall21, terminalOutcome21,
          callEncoding, callOutcomeCode, count, s']
      | terminal why =>
        refine ⟨p₁, ?_⟩
        have hnr : fatal why ≠ .Rejected := hfatalNotRejected why
        change retrySpec pr.attempt_secrets
            (prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
              pub compiled transport.Variant.S2 H)
            (fuel + 1) (count k) store p () =
          callEncoding payload fatal p₁ (callAnswers21 H (withCoins50 s' pc) (fuel + 1) k store).2
        simp [retrySpec, hp₁, hattk, attemptEncoding, attemptOutcomeCode, ho,
          hnr, callAnswers21, attemptAnswers21, terminalCall21, terminalOutcome21,
          callEncoding, callOutcomeCode, s']
      | refused reason =>
        have hnext : (k + 1) + fuel = 8 := by omega
        obtain ⟨p', hp'⟩ := ih (k + 1)
          (eval H (attemptCode21 (withCoins50 s' pc) k store)).2.store p₁ hnext hready₁
        refine ⟨p', ?_⟩
        change retrySpec pr.attempt_secrets
            (prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
              pub compiled transport.Variant.S2 H)
            (fuel + 1) (count k) store p () =
          callEncoding payload fatal p' (callAnswers21 H (withCoins50 s' pc) (fuel + 1) k store).2
        simp [retrySpec, hp₁, hattk, attemptEncoding, attemptOutcomeCode, ho,
          callAnswers21, attemptAnswers21, prependAttempt21, s']
        simpa [callCode_eval21, callEncoding, s', count] using hp'

/-- Generic retrying entry refinement from `AttemptOutcomeTarget` + `ProviderStepOutcome`. -/
theorem retrying_outcome_refinement {C D P : Type}
    (s : CallInputs21 C D)
    (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (Ready : PC50 → Nat → P → Prop)
    (initProvider : PC50 → P)
    (available : Fin 8 → Fin 16 → Bool)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (platform : I1.PlatformWord64)
    (hinit : ∀ pc, Ready pc 0 (initProvider pc))
    (hprov : ProviderStepOutcome pr Ready available secret)
    (hatt : AttemptOutcomeTarget s st chk dec pub compiled available secret payload fatal)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hpre : ∀ pc : PC50, publicPrecheck21 (withCoins50 { s with publicCheck := dec } pc) = true)
    (hfatalNotRejected : ∀ why, fatal why ≠ .Rejected)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy) :
    ∀ (pc : PC50) (H : Hash) (store : Store),
      ∃ p' : P,
        prover.prove_masked_retrying_from_timed_with_digest oracleDigest pr st chk
          pub compiled transport.Variant.S2 H store (initProvider pc) () =
        callEncoding payload fatal p'
          (eval H (honestCallGuarded21 (withCoins50 { s with publicCheck := dec } pc) store)).2 := by
  intro pc H store
  obtain ⟨p', hp'⟩ := retry_spec_outcome_refinement s pr st chk dec pub compiled Ready available
    secret payload fatal hprov hatt havail hfatalNotRejected hfatalOS hfatalZero pc H
    8 0 store (initProvider pc) rfl (hinit pc)
  refine ⟨p', ?_⟩
  rw [retrying_eq oracleDigest pr st chk pub compiled .S2 H store (initProvider pc) () platform]
  simp only [↓reduceIte]
  rw [honestCallGuarded_eval21, hpre pc]
  simp only [↓reduceIte]
  rw [← callCode_eval21]
  exact hp'

/-- Repaired main retry-loop theorem with the real `PublicationSecrets` provider and
`callEntropy available failure`: depends ONLY on `AttemptOutcomeTarget`, `PlatformWord64`,
`ZeroizingArrayRow 32/64`, `havail`, `hpre`, and the 3 `fatal` mappings. -/
theorem emitted_retrying_equals_model {C D : Type}
    (s : CallInputs21 C D)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (platform : I1.PlatformWord64)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32)
    (row64 : ZeroizingArrayRow 64#usize wrap64)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (hatt : AttemptOutcomeTarget s st chk dec pub compiled available
      (tapeSecret wrap32 available failure) payload fatal)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hpre : ∀ pc : PC50, publicPrecheck21 (withCoins50 { s with publicCheck := dec } pc) = true)
    (hfatalNotRejected : ∀ why, fatal why ≠ .Rejected)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy) :
    ∀ (pc : PC50) (H : Hash) (store : Store),
      ∃ p' : RealR1_client.publication.PublicationSecrets CallEntropyState,
        prover.prove_masked_retrying_from_timed_with_digest oracleDigest
          (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            (callEntropy available failure))
          st chk pub compiled transport.Variant.S2 H store (initPublicationSecrets pc) () =
        callEncoding payload fatal p'
          (eval H (honestCallGuarded21 (withCoins50 { s with publicCheck := dec } pc) store)).2 :=
  retrying_outcome_refinement s
    (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
      (callEntropy available failure))
    st chk dec pub compiled
    (fun pc k self => ProviderReady self pc k)
    initPublicationSecrets
    available
    (tapeSecret wrap32 available failure)
    payload fatal platform
    initPublicationSecrets_ready
    (publication_provider_step_outcome platform available failure wrap32 wrap64 row32 row64)
    hatt havail hpre hfatalNotRejected hfatalOS hfatalZero

/-- Specialization of `emitted_retrying_equals_model` when `s.publicCheck = dec`
(e.g., `CoreCheck` with `dec := s.publicCheck`). -/
theorem emitted_retrying_equals_model_self {C D : Type}
    (s : CallInputs21 C D)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (platform : I1.PlatformWord64)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32)
    (row64 : ZeroizingArrayRow 64#usize wrap64)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (hatt : AttemptOutcomeTarget s st chk s.publicCheck pub compiled available
      (tapeSecret wrap32 available failure) payload fatal)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hpre : ∀ pc : PC50, publicPrecheck21 (withCoins50 s pc) = true)
    (hfatalNotRejected : ∀ why, fatal why ≠ .Rejected)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy) :
    ∀ (pc : PC50) (H : Hash) (store : Store),
      ∃ p' : RealR1_client.publication.PublicationSecrets CallEntropyState,
        prover.prove_masked_retrying_from_timed_with_digest oracleDigest
          (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            (callEntropy available failure))
          st chk pub compiled transport.Variant.S2 H store (initPublicationSecrets pc) () =
        callEncoding payload fatal p'
          (eval H (honestCallGuarded21 (withCoins50 s pc) store)).2 := by
  have hs : { s with publicCheck := s.publicCheck } = s := withPublicCheck_eq_self s s.publicCheck rfl
  simpa only [hs] using emitted_retrying_equals_model s st chk s.publicCheck pub compiled platform
    available failure wrap32 wrap64 row32 row64 payload fatal hatt havail
    (by simpa only [hs] using hpre) hfatalNotRejected hfatalOS hfatalZero

#print axioms publication_provider_step_outcome
#print axioms retry_spec_outcome_refinement
#print axioms retrying_outcome_refinement
#print axioms emitted_retrying_equals_model
#print axioms emitted_retrying_equals_model_self

end PTOP.R2L.Asm2
end
