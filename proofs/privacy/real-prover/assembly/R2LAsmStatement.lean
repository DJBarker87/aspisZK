import ComposeInterface21P
import AspisPrivacyCertificate50P
import I1Final
import PathFrame

/-! # R2LAsmStatement — Target End-to-End Prover Assembly Statement & Gap Inventory

Committed before any proof (Deliverable 1 of job `gm-r2lasm`, frozen pin `pin-20261202-v2`,
format `pin3`).

## 1. Emitted Prover Entry Functions at the Frozen Pin (`pin-20261202-v2`)

Both `packages/client-default/src/ProverAspis/Funs.lean` and
`packages/client-quick/src/ProverAspis/Funs.lean` emit identical signatures:

| Role | Emitted Lean symbol (`ProverAspis.*`) | `client-default` | `client-quick` |
|---|---|---|---|
| Oracle-generic retrying prover core | `prover.prove_masked_retrying_from_timed_with_digest` | `Funs.lean:67757` | `Funs.lean:67757` |
| Publication wrapper (fixed `HostSha256`, `PublicationSecrets`, `CoreCheck`, `.S2`) | `RealR1_client.publication.prove_for_publication` | `Funs.lean:77943` | `Funs.lean:77976` |
| Publication finish (`pack`, `verify_unobserved`, `PROOF_BYTES`, `frame_for_publication`) | `RealR1_client.publication.finish_publication` | `Funs.lean:77871` | `Funs.lean:77904` |
| Durable ledger wrapper | `RealR1_client.publication.publish_with_ledger` | `Funs.lean:77979` | `Funs.lean:78012` |
| Directory durable wrapper | `RealR1_client.publication.prove_for_publication_durable` | `Funs.lean:78016` | `Funs.lean:78049` |
| FS-generic durable wrapper | `RealR1_client.publication.prove_for_publication_in` | `Funs.lean:78053` | `Funs.lean:78086` |
| OS durable entry (`StdFs` + `OsEntropy`) | `RealR1_client.publication.prove_for_publication_os` | `Funs.lean:78085` | `Funs.lean:78118` |
| Top-level payment entry | `publication_binding.prove_payment_for_publication_os` | `Funs.lean:78204` | `Funs.lean:78237` |

## 2. Ingredient Inventory, Frozen-Pin Status, and Exact Gaps

1. **Model many-payment privacy theorem**: `ManySpend.MfFix.privacy_many_payments` /
   `privacy_many_payments_unbounded` (`MfFixFinal.lean:40`, `MfFixUnbounded.lean:39`).
   - Status at frozen `pin3`: **BLOCKED** in `gm-mfpin3` (103 modules waiting on `gm-pin3redo`;
     compiled & audited at `relayer` format).
   - Gap: recompile on `pin3` once `gm-pin3redo` clears the 6 failed `pin3b` modules
     (`CompilerRowBuild34h`, `I3HostOracleCalls`, `I3ProveRoundTail`, `I3SampleSumStep`,
     `I3TerminalCheck`).
2. **Model single-call & retry program**: `PVSim.Causal.honestCallGuarded21`,
   `callCode21`, `attemptCode21`, `callAnswers21`, `attemptAnswers21`
   (`ComposeInterface21P.lean:263,441,458,467,470`), `withCoins50`, `coinsOf50`
   (`AspisPrivacyCertificate50P.lean:76,100`).
   - Status at frozen `pin3`: **COMPILED** in `pin3b-build-20261202/objects/`.
   - Gap: none.
3. **Emitted retry loop (value + oracle queries + persistent store + provider state)**:
   `R2LAsmRetry` (generalizes `R2LCallModel.retry_model` / `core_refinement` to track
   ordered oracle query traces `(eval H ...).1`, `PublicationSecrets` state transitions,
   entropy-error exits, and `entered = count (k + 1)` for `finish_publication`).
   - Status at frozen `pin3`: **THIS JOB** (`R2LAsmRetry.lean`), unblocked on `pin3`.
   - Gap: parameterized by ONE abstract per-attempt interface (`SingleAttemptProgramInterface`)
     and `publicPrecheck21 (withCoins50 s pc) = true` (since emitted retry entry checks only
     `variant = .S2`, not `sourcePublicCheck`).
4. **Entropy tape & `PublicationSecrets` provider**: `R2LAsmEntropy` (matches
   `R2LEffectsGmTimedAttempt.compiled_single_attempt_with_entropy` &
   `R2LEffectsGmEntropyCursor.provider_attempt_cursor_bookkeeping`).
   - Status at frozen `pin3`: **THIS JOB** (`R2LAsmEntropy.lean`), unblocked on `pin3`.
   - Gap: `ZeroizingArrayRow 32#usize wrap32`, `ZeroizingArrayRow 64#usize wrap64` (opaque
     `zeroize.Zeroizing` contract); OS `getrandom` modeled by `callEntropy available failure`
     over `PC50` with law `OSJointLaw264` / `KeysProduct55`.
5. **Single-attempt oracle program (Stages 1–6 & 8)**:
   `R2LEffectsGmTimedAttempt.compiled_single_attempt_source_program`,
   `R2LFactsStages.{stage5_c1_tree_whole_eq_free,stage6_whole_eq_free,stage8_non_sumcheck_whole_eq_free}`,
   `R2LExits*` (6/6 exits settled: 4 never, 2 model events).
   - Status at frozen `pin3`: **IN PROGRESS** in `gm-r2lpin3` (Batch 2 FEE `DOMAIN 38->42` +
     Batch 3 SUMCHECK `build_with_helper_mode` / `closure_3` / `r0.Public.transition`).
   - Gap: port & recompile on `pin3`; discharge `I3.CompileReturn32` (open hypothesis per payment,
     discharged for concrete exhibited payments in `R2LInhab2Final`/`R2LInhab3Final`, which ARE
     compiled in `r2l-pin3-20261202/objects/`).
6. **Single-attempt Stage 7 (linear-time folded sumcheck)**: `Pin3Fold*` / `Pin3Redo*`.
   - Status at frozen `pin3`: **SEPARATE LANE** (`gm-fold` / `gm-pin3redo`).
   - Gap: bridge `Pin3Fold` operational spec to `attemptCode21` Stage 7 (`Arith4` / `proveSumcheckProgram`)
     to inhabit `SingleAttemptProgramInterface`.
7. **All five guards at call sites**: `R2LGuards2CallSites.all_five_guards_decision2`.
   - Status at frozen `pin3`: **IN PROGRESS** in `gm-r2lpin3` (Batch 2 FEE `guard_eligible`, `DOMAIN`).
   - Gap: 1 non-adopted library row (`StdVecTryReserveExactContents`), 1 per-execution condition
     (`ActiveRowMasksReturned`), and `Package3SemanticInputsCanonical sem`.
8. **17 of 20 compiled-payment hypotheses**: `R2LAllPayments.all_compiled_payment_hypotheses`.
   - Status at frozen `pin3`: **BLOCKED** by `pin3b` failed modules (waiting on `gm-pin3redo`).
   - Gap: recompile on `pin3`; open hypotheses `CompileReturn32`, `weights_total`, `evaluation_total`.
9. **Post-retry publication & durable OS wrapper**:
   `RealR1_client.publication.finish_publication` (`pack`, `verify_unobserved`, `PROOF_BYTES`,
   `frame_for_publication`) and `publish_with_ledger` / `prove_for_publication_os`.
   - Status at frozen `pin3`: `PackIsPostProcessing` proved at old pin (Pkg 6); `HostSha256` ↔
     ideal `oracleDigest` and `StdFs`/`OsEntropy` ↔ `Store`/`callEntropy` are idealization boundaries.
   - Gap: `finish_publication` post-processing bridge on `pin3` (checking `selected_account_index = k`
     and `pack` / `verify_unobserved` / `frame_for_publication` preserve `attAdapter` wire output).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace PTOP.R2L.Asm

open Aeneas Aeneas.Std Result ProverAspis Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-! ### Core byte / oracle / counter adapters -/

/-- Explicit byte conversion from Aeneas `U8` to model `Byte`. -/
def sourceByte (b : U8) : AspisV8R19.DuplexFrames.Byte :=
  ⟨b.val % 256, Nat.mod_lt _ (by decide)⟩

/-- Flat byte address passed to the ideal oracle by `Digest32.digest`. -/
def digestAddress (parts : Slice (Slice U8)) : Bytes :=
  parts.val.flatMap (fun part => part.val.map sourceByte)

/-- Convert a 32-byte model `State` to an Aeneas `[u8; 32]`. -/
def sourceState (s : State) : Array U8 32#usize :=
  Array.make 32#usize (List.ofFn (fun i : Fin 32 => U8.ofNatCore (s i).val (s i).isLt)) (by simp)

/-- Ideal oracle instance of `ProverAspis.aspis_core.digest.Digest32 Hash`. -/
def oracleDigest : aspis_core.digest.Digest32 Hash where
  coremarkerCopyInst := { cloneInst := { clone := fun oracle => ok oracle } }
  digest oracle parts := ok (sourceState (oracle (digestAddress parts)))
  digest_into oracle parts _ := ok (sourceState (oracle (digestAddress parts)))

/-- The 8 caller nonce keys extracted from `pc : PC50` (`(coinsOf50 pc k).1`). -/
def sourceCallerKeys (pc : PC50) : Array (Array U8 32#usize) 8#usize :=
  Array.make 8#usize (List.ofFn (fun k : Fin 8 => sourceState (coinsOf50 pc k).1)) (by simp)

/-- Source machine attempt counter `0..8`, with exact wrapping `Usize` increment. -/
def count : Nat → Usize
  | 0 => 0#usize
  | n + 1 => Usize.wrapping_add (count n) 1#usize

abbrev AttemptValue := (alloc.vec.Vec U8) × prover.MaskedFixtureAudit

abbrev RetryResult (S P C : Type) := Result
  ((core.result.Result prover.RetriedProof verifier.Error) × S × P × C)

/-! ### Encoding of model attempt/call outcomes into emitted Rust return types -/

/-- Maps a model `AttemptResult21` at attempt `k` to the emitted `prove_masked_attempt_timed_with_digest`
return triple `(Result AttemptValue Error, Store, CoreCheck)`. -/
def attemptOutcomeCode (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error) (k : Nat) (o : AttemptOutcome21) :
    core.result.Result AttemptValue verifier.Error :=
  match o with
  | .refused _ => .Err .Rejected
  | .terminal why => .Err (fatal why)
  | .published p => .Ok (payload k p)

def attemptEncoding (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error) (k : Nat) (r : AttemptResult21) :
    Result ((core.result.Result AttemptValue verifier.Error) × Store × prover.NonDegenerateCheck) :=
  ok (attemptOutcomeCode payload fatal k r.outcome, r.store, ())

/-- Maps a model `CallResult21` and final provider state `p'` to the emitted
`prove_masked_retrying_from_timed_with_digest` return 4-tuple. -/
def callOutcomeCode (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error) (o : CallOutcome21) :
    core.result.Result prover.RetriedProof verifier.Error :=
  match o with
  | .exhausted => .Err .AttemptsExhausted
  | .invalidPublic | .invalidVariant => .Err .Semantic
  | .terminal why => .Err (fatal why)
  | .published k p => .Ok ⟨(payload k p).1, (payload k p).2, count (k + 1)⟩

def callEncoding {P : Type} (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error) (p' : P) (r : CallResult21) :
    RetryResult Store P prover.NonDegenerateCheck :=
  ok (callOutcomeCode payload fatal r.outcome, r.store, p', ())

/-- Wire reply projection matching `ManySpend.WireMulti.attAdapter` (`Publication × Nat`),
extracting `(p, attempts - 1)` on `.Ok retried`. -/
def attWireOfRetried (decode : AttemptValue → Option Publication)
    (r : core.result.Result prover.RetriedProof verifier.Error) : Option (Publication × Nat) :=
  match r with
  | .Ok rp => (decode (rp.proof, rp.audit)).map (fun p => (p, rp.attempts.val - 1))
  | .Err _ => none

/-! ### ONE Abstract Per-Attempt Interface (does not wait for Stage 7) -/

/-- Abstract provider contract over an arbitrary provider state `P` and state invariant `Ready`.
For each attempt `k < 8` with `Ready pc k p`:
- When model entropy succeeds (`getSecrets`), `pr.attempt_secrets p (count k)` returns
  `ok (.Ok (secret pc k), p')` with `Ready pc (k + 1) p'`.
- When model entropy fails (`getSecrets` returns `.error`), `pr.attempt_secrets p (count k)`
  returns `ok (.Err .Entropy, p')`, and the model attempt `attemptCode21` makes zero oracle
  queries, preserves `store`, and terminates with `.terminal .entropyOS` or `.terminal .entropyZero`. -/
structure ProviderStepInterface {C D P : Type}
    (s : CallInputs21 C D)
    (pr : prover.AttemptSecretsProvider P)
    (Ready : PC50 → Nat → P → Prop)
    (secret : PC50 → Nat → aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (fatal : Terminal21 → verifier.Error) : Prop where
  step : ∀ (pc : PC50) (k : Nat) (hk : k < 8) (p : P),
    Ready pc k p →
    ∃ p',
      (pr.attempt_secrets p (count k) = ok (.Ok (secret pc k), p') ∧ Ready pc (k + 1) p') ∨
      (pr.attempt_secrets p (count k) = ok (.Err .Entropy, p') ∧
        ∀ (H : Hash) (store : Store),
          (eval H (attemptCode21 (withCoins50 s pc) k store)).1 = [] ∧
          (eval H (attemptCode21 (withCoins50 s pc) k store)).2.store = store ∧
          ∃ why : Terminal21,
            (eval H (attemptCode21 (withCoins50 s pc) k store)).2.outcome = .terminal why ∧
            fatal why = .Entropy)

/-- ONE abstract per-attempt interface linking the emitted `prove_masked_attempt_timed_with_digest`
at attempt `k < 8` to the model's `attemptCode21 (withCoins50 s pc) k store`, capturing BOTH:
1. Exact outcome and persistent store equality (`attemptEncoding payload fatal k`), AND
2. Exact chronological oracle query trace equality (via any observer `Program` continuation `next`,
   so `eval H` executes the exact same ordered list of `(Bytes × State)` oracle reads).

This interface abstracts Stage 1–8 (including Stage 7 folded sumcheck, nonce reservation,
all five guards, and the post-oracle public check) so retry-loop and assembly proofs do not
wait for Stage 7. -/
def SingleAttemptProgramInterface {C D : Type}
    (s : CallInputs21 C D)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (secret : PC50 → Nat → aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error) : Prop :=
  ∀ {A : Type} (pc : PC50) (H : Hash) (store : Store) (k : Nat) (_hk : k < 8)
    (next : (core.result.Result AttemptValue verifier.Error × Store × prover.NonDegenerateCheck) →
      Program Bytes State (Result A)),
    Aeneas.Std.bind
      (prover.prove_masked_attempt_timed_with_digest oracleDigest st
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled transport.Variant.S2 H (secret pc k) store ())
      (fun out => (eval H (next out)).2) =
    (eval H (AspisV8R19.OracleProgramOps.bind
      (record (attemptCode21 (withCoins50 s pc) k store))
      (fun r => next (attemptOutcomeCode payload fatal k r.2.outcome, r.2.store, ())))).2

/-! ### Target Statements (Deliverable 1) -/

/-- Target call-level statement: for every oracle `H : Hash`, OS entropy tape `pc : PC50`,
and starting persistent store `store : Store`, running the emitted retrying prover entry
`prover.prove_masked_retrying_from_timed_with_digest` with `oracleDigest`, provider `pr`,
store `st`, `CoreCheck`, and `.S2` produces the EXACT same oracle query trace, persistent
store, and encoded outcome as `honestCallGuarded21 (withCoins50 s pc) store`. -/
def TargetEmittedProverEqualsModel {C D P : Type}
    (s : CallInputs21 C D)
    (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (initProvider : PC50 → P)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error) : Prop :=
  ∀ (pc : PC50) (H : Hash) (store : Store),
    ∃ p' : P,
      ∀ {A : Type}
        (next : (core.result.Result prover.RetriedProof verifier.Error × Store × P × prover.NonDegenerateCheck) →
          Program Bytes State (Result A)),
        Aeneas.Std.bind
          (prover.prove_masked_retrying_from_timed_with_digest oracleDigest pr st
            prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
            pub compiled transport.Variant.S2 H store (initProvider pc) ())
          (fun out => (eval H (next out)).2) =
        (eval H (AspisV8R19.OracleProgramOps.bind
          (record (honestCallGuarded21 (withCoins50 s pc) store))
          (fun r => next (callOutcomeCode payload fatal r.2.outcome, r.2.store, p', ())))).2

/-- Target many-payment corollary statement: for any probability mass function `mass`
(instantiated by the tape law `L.mass` of `ManySpend.MfFix.privacy_many_payments` /
`privacy_many_payments_unbounded`) and any campaign observation maps `obsEmitted`, `obsModel`,
`obsSim`, if the emitted prover produces the identical observation as the model prover on
every draw `d` (which follows from `TargetEmittedProverEqualsModel` + `attWireOfRetried`),
then the emitted prover inherits the exact model privacy bound `bound`. -/
def TargetManyPaymentCorollary {Data Obs : Type}
    (mass : (Data → Prop) → ℚ)
    (dist : ℚ → ℚ → ℚ)
    (obsEmitted obsModel obsSim : Data → Obs)
    (test : Obs → Prop) (bound : ℚ) : Prop :=
  (∀ d, obsEmitted d = obsModel d) →
  dist (mass (fun d => test (obsModel d))) (mass (fun d => test (obsSim d))) ≤ bound →
  dist (mass (fun d => test (obsEmitted d))) (mass (fun d => test (obsSim d))) ≤ bound

end PTOP.R2L.Asm
end
