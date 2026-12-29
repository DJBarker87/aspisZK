import Priv3.P6.Free
import nkwallet.join.ProverBaseNK
import nkwallet.join.OrdinarySampleNK
import nkwallet.join.MaskSamplerNK
import nkwallet.join.SeedDerivationNK
import nkwallet.join.TraceNoiseNK
import nkwallet.join.RetryScheduleNK
import nkwallet.join.ProverTranscriptNK
import nkwallet.join.ProverMerkleNK
import nkwallet.join.LogUpPoleNK
import Priv.P14.Owner
import Priv.P12.Wire
import Priv.P11.Paths
import Priv.P9.Expanders

namespace V2.ProverRefine2.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.Sound
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest V2.ZK.Hybrid.Lazy.PrivateDraws
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic AspisV2Prover.f5w24_prover AspisV2ProverPin8.aspis_core.field AspisV2ProverPin8.aspis_core.field.quintic AspisV2ProverPin8.f5w24_prover
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace AspisV2Prover.f5w24_verify AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace AspisV2ProverPin8.f5w24_verify
noncomputable section
open scoped V2.Sound.Concrete

set_option exponentiation.threshold 512

private def zeroBlk : Block := Array.repeat 32#usize 0#u8

/-! ## Honest per-assumption linking theorems for A1 to A5 against `Wire.real` / `campaignPrivacy`

This module links the local Rust prover-refinement theorems (`OrdinarySample`, `MaskSampler`,
`SeedDerivation`, `TraceNoise`, `RetrySchedule`, `ProverTranscript`, `ProverMerkle`, `LogUpPole`)
directly to the Lean 4.36 privacy model (`Priv.P9.Expanders`, `Priv.P11.Draw`, `Priv.P11.Paths`,
`Priv.P12.Wire`, `Priv.P14.Measure`, `Priv.P14.Owner`, `Priv.P15.FreeDisjoint`).

Scope discipline (no relabelling):
- **A5a (LogUp denominator poles):** DISCHARGED at zero statistical loss (`LogUpPole.lean`,
  `validPayment_of_valid_rustSkipOnPole`, `ownerPrivacy130_rustSkipOnPole`).
- **A1–A4 and A5b:** Local Rust-to-model links are proved below; operational/external premises
  (OS CSPRNG freshness, caller result-stripping and timing concealment, host `SingleOracle`,
  browser WASM SIMD128 SHA-256 equivalence) are stated explicitly.
- **Whole-body refinement of `prove_f5w24_attempt` to `Wire.real` (A5d)**, outer 8,250-cell
  `TRACE-NOISE` loop and running-counter transport (A2), lazy-private-coin RO equivalence (A3),
  and in-body nonce-store instantiation (A4) are explicitly recorded as **OPEN OBLIGATIONS**,
  not relabelled as premises.
-/

/-- Explicit projection from `prove_f5w24_with_master_seed`'s return type to `Wire.Result`
(`Priv.P12.Wire.Result`). Errors without a `Wire.Result` constructor (`Entropy`, `Allocation`,
`Merkle`, `Query`, `Rejected` outside the retry loop) map to `none`. Every `Error.Semantic` maps
to `failedSeed`; that is faithful only for the sampler and zero-secret aborts. The structural
`Error.Semantic` returns inside `prove_f5w24_attempt` (sumcheck and shape checks) are claimed
unreachable on valid witnesses, and that unreachability is not proved here. -/
def rustOutcomeToWire
    (r : core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize × U8) verifier.Error) :
    Option Wire.Result :=
  match r with
  | .Ok (proof, _ranks, attempt) =>
    if h : attempt.val < 8 then
      some (Wire.Result.proof ⟨attempt.val, h⟩ (bytes proof.val))
    else none
  | .Err verifier.Error.AttemptsExhausted => some Wire.Result.exhausted
  | .Err verifier.Error.Transcript => some Wire.Result.failedScan
  | .Err verifier.Error.Semantic => some Wire.Result.failedSeed
  | .Err _ => none

/-! ### Assumption A1: Public result surface and CSPRNG entropy -/

/-- **A1 local link to `Priv.P11.Draw.usable` / `Priv.P12.Wire.Result`.**
Proves:
- (a) `getrandom.fill` failure returns `Err Error.Entropy` (0 proof bytes; lies outside
  `Wire.Result`, since `Wire.real` draws `master_seed` uniformly without OS failure);
- (b) `getrandom.fill` success delegates directly to `prove_f5w24_with_master_seed`;
- (c) `sample_f_uniform_row` matches `pairRead sampleBasis` (used inside `Online.usable` in
  `Priv.P11.Draw`), returning `Err Error.Semantic` when `pairRead = none` — which corresponds
  directly to `Wire.Result.failedSeed` (contrary to the earlier imprecise note that it lay
  outside `Result`).

Remaining operational/external premises:
- OS CSPRNG `getrandom.fill` succeeds with fresh uniform independent 256-bit entropy;
- caller invokes `prove_f5w24` (stripping `(ranks, attempt)` outside the extracted slice) and
  conceals internal error variants and wall-clock retry durations;
- `HostOracle O` and `ArrayLtU64Spec`.

Still OPEN (not discharged here):
- Whole-body refinement of `prove_f5w24_attempt` and unreachability of `Error.Allocation`,
  `Error.Merkle`, `Error.Query`, and non-sampler `Error.Semantic` on valid witnesses. -/
theorem A1_entry_and_sampler_to_wire (O : Bytes → Block) (hH : HostOracle O)
    (hlt : ArrayLtU64Spec)
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (col_seed : Block) (row : U32) :
    (∀ (err : getrandom.error.Error) (s_out : Slice U8),
      getrandom.fill (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).1 =
        Result.ok (core.result.Result.Err err, s_out) →
      f5w24_prover.prove_f5w24_with_ranks «public» trace transport.Variant.S2 =
        Result.ok (core.result.Result.Err verifier.Error.Entropy)) ∧
    (∀ (s_out : Slice U8),
      getrandom.fill (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).1 =
        Result.ok (core.result.Result.Ok (), s_out) →
      f5w24_prover.prove_f5w24_with_ranks «public» trace transport.Variant.S2 =
        f5w24_prover.prove_f5w24_with_master_seed «public» trace transport.Variant.S2
          ((Array.to_slice_mut (Array.repeat 32#usize 0#u8)).2 s_out)) ∧
    (let b0 := O (fRowKey0 col_seed row)
     let b1 := O (fRowKey1 col_seed row)
     let pair : Pair := fun k => if k = 0 then value b0 else value b1
     let target := pairRead sampleBasis pair
     ∃ r : core.result.Result Quintic verifier.Error,
       f5w24_prover.sample_f_uniform_row f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
         col_seed row = Result.ok r ∧
       (∀ v, target = some v → ∃ q, r = .Ok q ∧ CanonF q ∧ absF q = v) ∧
       (target = none → r = .Err verifier.Error.Semantic ∧
         rustOutcomeToWire (core.result.Result.Err verifier.Error.Semantic) =
           some Wire.Result.failedSeed)) := by
  refine ⟨fun err s_out hfail =>
      prove_f5w24_with_ranks_entropy_failure «public» trace transport.Variant.S2 err s_out hfail,
    fun s_out hok =>
      prove_f5w24_with_ranks_delegates «public» trace transport.Variant.S2 s_out hok, ?_⟩
  have hrow := sample_f_uniform_row_refines f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O
    (host_digest_spec hH) hlt col_seed row
  obtain ⟨r, hr, hok, hnone⟩ := hrow
  have hpr : pairRead sampleBasis
      (fun k => if k = 0 then value (O (fRowKey0 col_seed row)) else value (O (fRowKey1 col_seed row))) =
      samplePair sampleBasis
        (value (O (fRowKey0 col_seed row)), value (O (fRowKey1 col_seed row))) := by
    unfold pairRead finTwoArrowEquiv
    rfl
  refine ⟨r, hr, ?_, ?_⟩
  · intro v hv
    rw [hpr] at hv
    exact hok v hv
  · intro hn
    rw [hpr] at hn
    exact ⟨hnone hn, rfl⟩

/-! ### Assumption A2: Two-block `TRACE-NOISE` rejection window and counter schedule -/

/-- Exact key agreement between `traceNoiseKey` (hashed by `apply_hiding_noise_24.draw`) and
`Schedule.blockKey` (`Priv.P9.Expanders`) at the model's fixed-pair counter `2 * j.1 + b`. -/
theorem trace_noise_key_matches_expanders
    (x : AllWords) (u : Fin 8) (j : Blocks 8250) (seed : Block)
    (hseed : x (blockSource (u, .inr (.inl j))) = value seed) :
    traceNoiseKey seed (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counter j) = blockKey x (u, .inr (.inl j)) := by
  unfold traceNoiseKey blockKey blockPrefix suffix noise
  rw [hseed, octets_value]
  rfl

/-- **A2 local link to `P6.Free`, `Priv.P6.Words.baseWord`, `Priv.P9.Expanders`, and
`Priv.P14.Owner.owner_campaignBound_enclosure`.**
Proves:
- (a) `is_free_base_cell_24` matches `Concrete.width` (`P6/Free.lean`) on all 27,621 cells
  `row < 1023, col < 27`, and marks all 27 cells of balancing row 1023 free;
- (b) single-call `apply_hiding_noise_24.draw` matches `PrivateDraws.baseWord` on acceptance and
  advances `draw_loop0` to `counter + 2` on double rejection;
- (c) at counter `2 * j.1 + b`, the hashed key equals `Priv.P9.Expanders.blockKey`;
- (d) charging the `2^(-496)`-per-cell coupling tail across `8,250` cells, `8` attempts, and
  `n = 2^20` payments (and even charging the `2^(-248)` single-block counter-shift event) keeps
  `campaignBound (2^20) (2^96) (2^20) (2^20)` strictly below `620901 / 10^45 < dy 130`
  (preserving `130.242762` bits).

Still OPEN (not discharged here):
- Refining the outer 8,250-cell loop and row-1023 balancing in `apply_hiding_noise_24`
  (`f5w24_trace.rs:476-504`);
- Formal RO transport from Rust's running counter (`0, 1, 2, ...`, advancing by 1 on a
  first-block hit) to `Priv.P9.Expanders`'s fixed disjoint pairs `{2*j, 2*j + 1}`;
- Operational premise: local timing non-observability on `2^31 - 1` hits. -/
theorem A2_trace_noise_to_expanders_and_bound {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (row col : Usize) (hr : row.val < 1023) (hc : col.val < 27)
    (counter : U64) (hcnt : counter.val + 2 < 2^64)
    (x : AllWords) (u : Fin 8) (j : Blocks 8250)
    (hseed : x (blockSource (u, .inr (.inl j))) = value seed) :
    (aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24 row col =
      Result.ok (decide (27 - V2.ZK3.Concrete.width (row.val / 16) (row.val % 16) ≤ col.val))) ∧
    (aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24 1023#usize col = Result.ok true) ∧
    (let b0 := O (traceNoiseKey seed counter.val)
     let b1 := O (traceNoiseKey seed (counter.val + 1))
     let pair : Pair := fun i => if i = 0 then value b0 else value b1
     (∀ m, baseWord pair = some m →
       ∃ (w : M31) (c' : U64),
         apply_hiding_noise_24.draw inst hash seed counter = Result.ok (w, c') ∧
         CanonM31 w ∧ absM31 w = m ∧
         (c'.val = counter.val + 1 ∨ c'.val = counter.val + 2)) ∧
     (baseWord pair = none →
       apply_hiding_noise_24.draw_loop0 inst hash seed counter =
         apply_hiding_noise_24.draw_loop0 inst hash seed
           (U64.wrapping_add (U64.wrapping_add counter 1#u64) 1#u64))) ∧
    (traceNoiseKey seed (V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counter j) = blockKey x (u, .inr (.inl j))) ∧
    (Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
        (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 < dy 130 ∧
     Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
        (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 248 < dy 130) := by
  refine ⟨is_free_base_cell_24_refines row col hr hc,
    is_free_base_cell_24_balance_row col hc,
    ⟨fun m hm => trace_noise_draw_matches_baseWord inst hash O hO seed counter hcnt m hm,
     fun hnone => trace_noise_draw_double_reject_continues inst hash O hO seed counter hcnt hnone⟩,
    trace_noise_key_matches_expanders x u j seed hseed, ?_⟩
  have hhi := Joint.owner_campaignBound_enclosure.2
  constructor
  · have htail : (620901 / 10 ^ 45 : ℝ) + (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 < dy 130 := by
      norm_num [dy]
    linarith
  · have hshift : (620901 / 10 ^ 45 : ℝ) + (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 248 < dy 130 := by
      norm_num [dy]
    linarith

/-! ### Assumption A3: Eager versus lazy 8-attempt derivation -/

/-- **A3 local link to `Priv.P8.Derivation.request` and `Priv.P12.Wire.Result`.**
Proves:
- `MAX_ATTEMPTS = 8` and `attemptSeed` matches `Priv.P8.Derivation.request` slot `(i, 0)` for `i ≠ 0`;
- Under explicit setup hypotheses `hs1024`, `hs256` and attempt-oracle abstraction `hattempt`,
  `prove_f5w24_with_master_seed` evaluates to `retryScheduleSpec res 8 0`, which maps via
  `rustOutcomeToWire` to:
  - `Wire.Result.proof i (bytes proof.val)` when attempts `< i` reject and attempt `i` succeeds;
  - `Wire.Result.exhausted` (from `Err Error.AttemptsExhausted`, NOT `Err Error.Rejected`) when
    all 8 attempts return `Err Error.Rejected`;
  - `Wire.Result.failedScan` on `Err Error.Transcript` and `Wire.Result.failedSeed` on
    `Err Error.Semantic`.

Still OPEN (not discharged here):
- Discharging `hattempt` (whole-body refinement of `prove_f5w24_attempt` to `Wire.real`'s
  per-attempt verdict and `Wire.encode`) is an OPEN OBLIGATION, not a premise;
- Formal RO equivalence between lazy private-coin derivation (skipping attempts `> a`) and
  `Wire.real`'s eager 8-attempt derivation (`Priv.P11.Draw.draw`) is OPEN (`lean/P14/` proves
  lazy *public* reads via `needed`, not lazy private coins);
- Operational premise: wall-clock proving time proportional to winning attempt index is
  unobservable. -/
theorem A3_retry_schedule_to_wire_result (O : Bytes → Block) (hH : HostOracle O)
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (master_seed : Block) (pub : Derivation.Public) (stmt : Digest) (x : Derivation.Tape)
    (hx0 : x 0 = value master_seed)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hs1024 : f5w24_prover.SharedLoPoints.new f5w24_prover.STREAM_BLOCK =
      Result.ok (core.result.Result.Ok shared1024))
    (hs256 : (do
        let i ← f5w24_prover.SUBTREE_LEAVES
        f5w24_prover.SharedLoPoints.new i) =
      Result.ok (core.result.Result.Ok shared256))
    (res : Fin 8 → core.result.Result (alloc.vec.Vec U8 × Array Usize 4#usize) verifier.Error)
    (hattempt : ∀ i : Fin 8,
      f5w24_prover.prove_f5w24_attempt f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
        «public» trace shared1024 shared256 () (attemptSeed O master_seed i) =
      Result.ok (res i)) :
    f5w24_prover.MAX_ATTEMPTS = 8#u8 ∧
    (∀ i : Fin 8, i ≠ 0 →
      attemptSeed O master_seed i = O ((Derivation.request pub stmt x (i, 0)).getD [])) ∧
    f5w24_prover.prove_f5w24_with_master_seed «public» trace transport.Variant.S2 master_seed =
      Result.ok (retryScheduleSpec res 8 0#u8 rfl) ∧
    (∀ (i : Fin 8) (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize),
      (∀ j : Fin 8, j.val < i.val → res j = core.result.Result.Err verifier.Error.Rejected) →
      res i = core.result.Result.Ok (proof, ranks) →
      rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl) =
        some (Wire.Result.proof i (bytes proof.val))) ∧
    ((∀ j : Fin 8, res j = core.result.Result.Err verifier.Error.Rejected) →
      retryScheduleSpec res 8 0#u8 rfl = core.result.Result.Err verifier.Error.AttemptsExhausted ∧
      rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl) = some Wire.Result.exhausted) ∧
    (∀ (i : Fin 8),
      (∀ j : Fin 8, j.val < i.val → res j = core.result.Result.Err verifier.Error.Rejected) →
      res i = core.result.Result.Err verifier.Error.Transcript →
      rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl) = some Wire.Result.failedScan) ∧
    (∀ (i : Fin 8),
      (∀ j : Fin 8, j.val < i.val → res j = core.result.Result.Err verifier.Error.Rejected) →
      res i = core.result.Result.Err verifier.Error.Semantic →
      rustOutcomeToWire (retryScheduleSpec res 8 0#u8 rfl) = some Wire.Result.failedSeed) := by
  refine ⟨max_attempts_eq,
    fun i hi => attemptSeed_matches_derivation O master_seed pub stmt x hx0 i hi,
    prove_f5w24_with_master_seed_refines O hH «public» trace master_seed shared1024 shared256
      hs1024 hs256 res hattempt, ?_, ?_, ?_, ?_⟩
  · intro i proof ranks hprev hok
    rw [retryScheduleSpec_first_ok res i proof ranks hprev hok]
    unfold rustOutcomeToWire
    have hval : (UScalar.ofNatCore i.val (by change i.val < 256; have := i.isLt; omega) : U8).val = i.val := rfl
    simp [hval, i.isLt]
  · intro hall
    rw [retryScheduleSpec_all_rejected res hall]
    exact ⟨rfl, rfl⟩
  · intro i hprev htr
    rw [retryScheduleSpec_fatal_abort res i verifier.Error.Transcript (by intro h; cases h) hprev htr]
    rfl
  · intro i hprev hsem
    rw [retryScheduleSpec_fatal_abort res i verifier.Error.Semantic (by intro h; cases h) hprev hsem]
    rfl

/-! ### Assumption A4: Per-attempt non-durable nonce store -/

/-- **A4 local link to `Priv.P6.Forest.context` and `Priv.P8.Derivation.request` slot `(i, 5)`.**
Proves:
- A fresh `InMemoryStateOnlyMaskNonceStore::default()` accepts any `(stmt_digest, mask_nonce)`
  pair on its first `reserve` call (under `FreshBTreeSetInsertSpec`), confirming it provides
  zero cross-payment replay protection;
- `StateOnlyHidingContext.encode` matches `Priv.P6.Forest.context` and
  `pool_v1_private_attempt_binding_with_digest` matches `Priv.P8.Derivation.request` slot `(i, 5)`.

Remaining operational/external premises:
- Every payment invocation uses a fresh independent CSPRNG `master_seed` with no cross-payment
  replay (mirrors the independent uniform `AllWords` draws across `n` payments in `Wire.real`);
- `FreshBTreeSetInsertSpec` and `HostOracle O`.

Still OPEN (not discharged here):
- Proving that `prove_f5w24_attempt` (`f5w24_prover.rs:1513`) instantiates and drops a fresh
  `InMemoryStateOnlyMaskNonceStore::default()` on each attempt (part of whole-body refinement). -/
theorem A4_nonce_store_and_context_to_derivation (hbt : FreshBTreeSetInsertSpec)
    (O : Bytes → Block) (hH : HostOracle O)
    (precommit stmt_digest mask_nonce : Block) :
    (∃ store store',
      aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default =
        Result.ok store ∧
      aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
        store stmt_digest mask_nonce = Result.ok (true, store')) ∧
    (let ctx : aspis_core.state_only_hiding.StateOnlyHidingContext :=
      { statement_digest := stmt_digest
        mask_nonce := mask_nonce
        mask_layout_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
        layout_factor_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }
     let ctxBytes := [1] ++ octets (value stmt_digest) ++
       (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints)
     (∃ enc,
        aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1
          stmt_digest mask_nonce = Result.ok ctx ∧
        aspis_core.state_only_hiding.StateOnlyHidingContext.encode ctx = Result.ok enc ∧
        bytes enc.val = ctxBytes) ∧
     aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest
       f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () precommit ctx =
       Result.ok (O (Derivation.bindDomain ++ octets (value precommit) ++
         (ctxBytes ++ Derivation.descriptor)))) :=
  ⟨in_memory_nonce_store_accepts_any_fresh_pair hbt stmt_digest mask_nonce,
   context_encode_refines stmt_digest mask_nonce,
   attempt_binding_refines f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O
     (host_digest_spec hH) precommit stmt_digest mask_nonce⟩

/-! ### Assumption A5: Split cleanly into A5a (LogUp poles — DISCHARGED), A5b (host SHA-256),
A5c (browser WASM SIMD128 SHA-256 premise), and A5d (whole-body refinement — OPEN) -/

/-- **A5a (DISCHARGED at zero loss) + A5b (host FIPS 180-4 SHA-256 `SingleOracle`).**
Proves:
- **A5a (LogUp poles — DISCHARGED at zero statistical loss):** `ValidPayment` and
  `ownerPrivacy130` (`dy 130` at `n = k = p = 2^20`, `q = 2^96`, `130.242762` bits) hold directly
  for Rust's skip-on-pole helper `rustActOf` with ZERO `< 2^(-147)` pole charge, paired with
  `quintic_ne_zero_self` backing `copy_helper_double_pole_skips`;
- **A5b (Host `SingleOracle O` constrained to FIPS 180-4 `sha256Real`):** `O = sha256Real`
  (rejecting `constZeroOracle` via `singleOracle_not_constZero`), host `salt_at` equals host
  `salt_into`, host `reduce_subtree_root ... true` equals `reduce_subtree_root ... false` (both
  computing `merkleLevels sha256Real 8 256 buf`), and `private_leaf_hash_with_digest` plus
  `TranscriptF5.new` evaluate `sha256Real`.

Explicitly NOT discharged here:
- **A5c (Browser WASM SIMD128 SHA-256 — explicit implementation-equivalence premise):**
  `AspisV2Prover/Funs.lean` extracts only the host `sha2::Sha256` fallback (`speed_kernels.rs:1098-1252`),
  not the browser WASM SIMD128 kernel (`speed_kernels.rs:522-1096`). Equivalence of the WASM
  SIMD128 kernel to FIPS 180-4 SHA-256 is an explicit named implementation-equivalence premise
  backed by differential testing under `docs/v2-128/prover-refine2/simd-diff/`.
- **A5d (Whole-body refinement of `prove_f5w24_attempt` to `Wire.real` — OPEN OBLIGATION):**
  Refining the remaining algebraic, polynomial/LDE, sumcheck, folding, rank-guard, and
  serialisation body of `prove_f5w24_attempt` to `Wire.real` is an OPEN OBLIGATION, not a premise. -/
theorem A5_logup_discharged_and_host_sha256_link (O : Bytes → Block) (hS : SingleOracle O)
    (salt_buf : Array U8 36#usize) (salt_seed : Block) (u : Usize) (hu : u.val < 2^32)
    (hpref : salt_buf.val.take 32 = salt_seed.val)
    (buf : Slice Block) (hbuf : buf.val.length = 256)
    (tag : U8) (payload : Slice U8) (salt sem_state : Block)
    (a : V2.ZK.Campaign.Seeded.Online.Input) (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
    (v : V2.ZK.Honest.ValidTrace (V2.Sound.IOP.Payment.relation a.statement D)) :
    -- A5a: Zero-loss LogUp skip-on-pole ValidPayment + double-pole check:
    ValidPayment a (coeffWitness v.1) (rustActOf a.statement (coeffWitness v.1)) ∧
    (core.cmp.PartialEq.ne.trait_default
      aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
      aspis_core.field.quintic.Quintic.ZERO
      aspis_core.field.quintic.Quintic.ZERO = Result.ok false) ∧
    -- A5b: SingleOracle forces O = sha256Real (rejecting constZeroOracle) on host kernels:
    (O = sha256Real ∧ ¬ SingleOracle (fun _ => Array.repeat 32#usize 0#u8)) ∧
    (∃ d buf',
      f5w24_prover.salt_at f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () salt_seed u =
        Result.ok d ∧
      speed_kernels.sha256_fast.salt_into salt_buf (UScalar.cast .U32 u) = Result.ok (d, buf') ∧
      d = sha256Real (octets (value salt_seed) ++ le32 u.val)) ∧
    (let expected := (merkleLevels sha256Real 8 256 buf.val)[0]?.getD zeroBlk
     ∃ buf_fast buf_scalar : Slice Block,
       f5w24_prover.reduce_subtree_root f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
         buf true = Result.ok (expected, buf_fast) ∧
       f5w24_prover.reduce_subtree_root f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
         buf false = Result.ok (expected, buf_scalar) ∧
       buf_fast.val = buf_scalar.val) ∧
    (aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
      f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () tag payload salt =
      Result.ok (sha256Real ([16, byte tag] ++ bytes payload.val ++ octets (value salt)))) ∧
    (TranscriptF5.new f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
      sem_state transport.Variant.S2 =
      Result.ok { state := sha256Real (transcriptP3Domain ++ [2] ++ octets (value sem_state)), hash := () }) := by
  have hOeq : O = sha256Real := hS.isSha256
  refine ⟨validPayment_of_valid_rustSkipOnPole a D v,
    quintic_ne_zero_self,
    ⟨hOeq, singleOracle_not_constZero⟩, ?_, ?_, ?_, ?_⟩
  · have h1 := salt_at_refines f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O
      (host_digest_spec hS.host) salt_seed u hu
    have hcast : (UScalar.cast .U32 u).val = u.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change u.val < 2^32; exact hu)
    obtain ⟨buf', h2, _⟩ := salt_into_refines O hS.fast salt_buf salt_seed (UScalar.cast .U32 u) hpref
    rw [hcast] at h2
    rw [hOeq] at h1 h2
    exact ⟨sha256Real (octets (value salt_seed) ++ le32 u.val), buf', h1, h2, rfl⟩
  · have hm := reduce_subtree_root_fast_eq_scalar O hS buf hbuf
    rw [hOeq] at hm
    exact hm
  · have hleaf := private_leaf_hash_refines f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O
      (host_digest_spec hS.host) tag payload salt
    rwa [hOeq] at hleaf
  · have htr := transcript_new_refines f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O
      (host_digest_spec hS.host) sem_state
    rwa [hOeq] at htr

#print axioms A1_entry_and_sampler_to_wire
#print axioms trace_noise_key_matches_expanders
#print axioms A2_trace_noise_to_expanders_and_bound
#print axioms A3_retry_schedule_to_wire_result
#print axioms A4_nonce_store_and_context_to_derivation
#print axioms A5_logup_discharged_and_host_sha256_link

end
end V2.ProverRefine2.NK
