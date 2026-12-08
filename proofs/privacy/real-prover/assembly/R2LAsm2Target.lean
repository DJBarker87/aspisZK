import R2LAsmStatement

/-! # R2LAsm2Target — Repaired Single-Attempt Outcome Target (Post-Audit 24)

Replaces the Audit 24-refuted `Stages1To8AttemptBridge` (C1) and `SingleAttemptFullInterface` (C2).
Target for partner jobs `gm-r2lb4` and `gm-r2lx8`:

1. `AttemptOutcomeTarget`: parameterized by check instance `chk : prover.AttemptCheck Unit`
   (instantiated by `CoreCheck` with `s.publicCheck`, or `NonDegenerateCheck` with the model's
   non-degeneracy test) and its decision function `dec : PublicChallenges7 → Bool`.
   - Equates the emitted `prover.prove_masked_attempt_timed_with_digest` directly to
     `attemptEncoding payload fatal k.val (eval H (attemptCode21 (withCoins50 { s with publicCheck := dec } pc) k.val store)).2`
     for every `pc : PC50`, `H : Hash`, `store : Store`, `k : Fin 8` satisfying
     `getSecrets (coinsOf50 pc k) (available k) = .ok sec`.
   - No `attProg`, no query-trace field, no model copy on the emitted side.
2. Non-applicability of Audit 24's counterexamples (C1, C2):
   - `attemptOutcomeTarget_excludes_entropy_error`: any `(pc, k)` with
     `getSecrets (coinsOf50 pc k) (available k) = .error b` contradicts the premise
     `getSecrets ... = .ok sec`.
   - `attemptOutcomeTarget_holds_on_all_entropy_error`: when `available := fun _ _ => false`,
     `AttemptOutcomeTarget` holds unconditionally for the real emitted function without forcing
     `.Err .Entropy` (showing Audit 24's entropy-error refutations do not apply).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Asm2

open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PTOP.R2L.Asm

/-- Repaired single-attempt outcome target (replaces `Stages1To8AttemptBridge` and
`SingleAttemptFullInterface`). Parameterized by check instance `chk` and its decision
function `dec` (`CoreCheck` with `publicCheck`; `NonDegenerateCheck` with the model's
non-degeneracy test). Guarded on `getSecrets (coinsOf50 pc k) (available k) = .ok sec`
because entropy errors are raised by `PublicationSecrets`, outside this function. -/
def AttemptOutcomeTarget {C D : Type}
    (s : CallInputs21 C D)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (secret : PC50 → Nat → aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error) : Prop :=
  ∀ (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) (sec : Secrets),
    getSecrets (coinsOf50 pc k) (available k) = .ok sec →
    prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
      pub compiled transport.Variant.S2 H (secret pc k.val) store () =
      attemptEncoding payload fatal k.val
        (eval H (attemptCode21 (withCoins50 { s with publicCheck := dec } pc) k.val store)).2

/-- When `s.publicCheck = dec`, `{ s with publicCheck := dec } = s`. -/
theorem withPublicCheck_eq_self {C D : Type} (s : CallInputs21 C D)
    (dec : PublicChallenges7 → Bool) (hdec : s.publicCheck = dec) :
    { s with publicCheck := dec } = s := by
  cases s
  cases hdec
  rfl

/-- Audit 24's entropy-error counterexample premise (`getSecrets ... = .error b`) directly
excludes the premise `getSecrets ... = .ok sec` of `AttemptOutcomeTarget`. -/
theorem attemptOutcomeTarget_excludes_entropy_error
    (available : Fin 8 → Fin 16 → Bool)
    (pc : PC50) (k : Fin 8) (b : Bool)
    (herr : getSecrets (coinsOf50 pc k) (available k) = .error b) :
    ¬ ∃ sec : Secrets, getSecrets (coinsOf50 pc k) (available k) = .ok sec := by
  rintro ⟨sec, hok⟩
  rw [herr] at hok
  cases hok

/-- `AttemptOutcomeTarget` is unaffected by the value of `secret` on entropy-error attempts. -/
theorem attemptOutcomeTarget_congr_on_ok {C D : Type}
    (s : CallInputs21 C D)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (secret₁ secret₂ : PC50 → Nat → aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (hagree : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      secret₁ pc k.val = secret₂ pc k.val) :
    AttemptOutcomeTarget s st chk dec pub compiled available secret₁ payload fatal ↔
    AttemptOutcomeTarget s st chk dec pub compiled available secret₂ payload fatal := by
  constructor <;> intro h pc H store k sec hok
  · rw [← hagree pc k sec hok]
    exact h pc H store k sec hok
  · rw [hagree pc k sec hok]
    exact h pc H store k sec hok

/-- When all OS entropy draws are unavailable (`available := fun _ _ => false`),
`getSecrets` returns `.error _` for every `(pc, k)`. -/
theorem getSecrets_all_unavailable (c : Coins) :
    ∃ b : Bool, getSecrets c (fun _ => false) = .error b := by
  unfold getSecrets
  split
  · refine ⟨true, ?_⟩
    have hfr : List.finRange 16 = ⟨0, by decide⟩ :: (List.finRange 16).tail := by
      decide
    rw [hfr]
    simp [entropy]
  · exact ⟨false, rfl⟩

/-- Concrete non-vacuity / Audit 24 contrast: on the all-unavailable tape
(`available := fun _ _ => false`, where Audit 24's `Stages1To8AttemptBridge` is refuted and
`SingleAttemptFullInterface` forces `.Err .Entropy`), `AttemptOutcomeTarget` holds
unconditionally for the real emitted `prover.prove_masked_attempt_timed_with_digest`. -/
theorem attemptOutcomeTarget_holds_on_all_entropy_error {C D : Type}
    (s : CallInputs21 C D)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (secret : PC50 → Nat → aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error) :
    AttemptOutcomeTarget s st chk dec pub compiled (fun _ _ => false) secret payload fatal := by
  intro pc H store k sec hok
  obtain ⟨b, herr⟩ := getSecrets_all_unavailable (coinsOf50 pc k)
  exact False.elim (attemptOutcomeTarget_excludes_entropy_error (fun _ _ => false) pc k b herr ⟨sec, hok⟩)

#print axioms attemptOutcomeTarget_excludes_entropy_error
#print axioms attemptOutcomeTarget_congr_on_ok
#print axioms getSecrets_all_unavailable
#print axioms attemptOutcomeTarget_holds_on_all_entropy_error

end PTOP.R2L.Asm2
end
