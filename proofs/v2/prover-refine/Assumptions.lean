import ProverBase
import OrdinarySample
import MaskSampler
import SeedDerivation
import TraceNoise
import RetrySchedule
import ProverTranscript
import ProverMerkle

namespace V2.ProverRefine
open Aeneas Aeneas.Std AspisV2Prover V2.Sound
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest V2.ZK.Hybrid.Lazy.PrivateDraws
open aspis_core.field aspis_core.field.quintic f5w24_prover
open aspis_statement.pool_v1.f5w24_trace f5w24_verify
noncomputable section

private def zeroBlk : Block := Array.repeat 32#usize 0#u8

/-! ## Formal status of privacy modelling assumptions A1 to A5

This module collects the proved prover-refinement theorems from Parts 1 to 3
(`OrdinarySample`, `MaskSampler`, `SeedDerivation`, `TraceNoise`, `RetrySchedule`,
`ProverTranscript`, `ProverMerkle`) into five explicit status theorems corresponding to
assumptions A1 to A5 of `docs/v2-128/LEAN-P15.md` and `docs/v2-128/REFEREE-LEAN-P15.md`.

Each theorem makes every remaining external premise explicit in its hypotheses and never
assumes its conclusion.
-/

/-- **Assumption A1 (reduced to smaller named premises).**
Discharges:
- `prove_f5w24_with_ranks` returns `Err Error.Entropy` (0 proof bytes published) on `getrandom.fill`
  failure, and delegates directly to `prove_f5w24_with_master_seed` on success;
- `sample_f_uniform_row` implements exact 2-try rejection sampling (`samplePair sampleBasis`) and
  returns `Err Error.Semantic` on double rejection (confirming Finding F7).

Remaining named premises:
1. `getrandom.fill` returns fresh uniform 256-bit OS entropy without failure;
2. callers invoke `prove_f5w24` (stripping `(ranks, attempt)` from `prove_f5w24_with_ranks`) and
   conceal internal `Error` variants and wall-clock retry durations;
3. `HostOracle O` and `ArrayLtU64Spec` for the external Rust/C SHA-256 and array comparison stubs;
4. distinguishing `Error.Semantic` (immediate abort) from `Error.Rejected` (retry) lies outside
   `P6.Stop.Result`. -/
theorem A1_surface_and_entropy_reduced (O : Bytes → Block) (hH : HostOracle O)
    (hlt : ArrayLtU64Spec)
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (col_seed : Block) (row : U32) :
    -- (a) Entropy failure aborts with `Error.Entropy` (0 proof bytes published):
    (∀ (err : getrandom.error.Error) (s_out : Slice U8),
      getrandom.fill (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).1 =
        Result.ok (core.result.Result.Err err, s_out) →
      f5w24_prover.prove_f5w24_with_ranks «public» trace transport.Variant.S2 =
        Result.ok (core.result.Result.Err verifier.Error.Entropy)) ∧
    -- (b) Successful `getrandom.fill` delegates directly to `prove_f5w24_with_master_seed`:
    (∀ (s_out : Slice U8),
      getrandom.fill (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).1 =
        Result.ok (core.result.Result.Ok (), s_out) →
      f5w24_prover.prove_f5w24_with_ranks «public» trace transport.Variant.S2 =
        f5w24_prover.prove_f5w24_with_master_seed «public» trace transport.Variant.S2
          ((Array.to_slice_mut (Array.repeat 32#usize 0#u8)).2 s_out)) ∧
    -- (c) `sample_f_uniform_row` implements exact 2-try rejection (`samplePair`) and returns
    -- `Error.Semantic` on double rejection (confirming F7):
    (let b0 := O (fRowKey0 col_seed row)
     let b1 := O (fRowKey1 col_seed row)
     let target := samplePair sampleBasis (value b0, value b1)
     ∃ r : core.result.Result Quintic verifier.Error,
       f5w24_prover.sample_f_uniform_row f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
         col_seed row = Result.ok r ∧
       (∀ v, target = some v → ∃ q, r = .Ok q ∧ CanonF q ∧ absF q = v) ∧
       (target = none → r = .Err verifier.Error.Semantic)) :=
  ⟨fun err s_out hfail =>
     prove_f5w24_with_ranks_entropy_failure «public» trace transport.Variant.S2 err s_out hfail,
   fun s_out hok =>
     prove_f5w24_with_ranks_delegates «public» trace transport.Variant.S2 s_out hok,
   sample_f_uniform_row_refines f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O
     (host_digest_spec hH) hlt col_seed row⟩

/-- **Assumption A2 (reduced to exact `2^(-496)`-per-cell tail difference).**
Discharges:
- exact agreement between `is_free_base_cell_24` and post-Pass-15 `P6/Free.lean` across all
  `1,023 × 27 = 27,621` noise-loop cells plus row-1023 balancing;
- exact equality with `PrivateDraws.baseWord` on the `1 - 2^(-496)` acceptance event;
- exact continuation to `counter + 2` on the complementary `2^(-496)` double-rejection event.

Remaining named premises:
1. The `2^(-496)`-per-cell tail difference between the 2-block cap in `P6/Words.lean` and the
   unbounded rejection loop in `apply_hiding_noise_24.draw`;
2. Local timing non-observability on `2^31 - 1` hits;
3. `DigestSpec` for the SHA-256 oracle `O`. -/
theorem A2_trace_noise_window_reduced {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (row col : Usize) (hr : row.val < 1023) (hc : col.val < 27)
    (counter : U64) (hcnt : counter.val + 2 < 2^64) :
    (aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24 row col =
      Result.ok (decide (27 - V2.ZK.Concrete.width (row.val / 16) (row.val % 16) ≤ col.val))) ∧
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
           (U64.wrapping_add (U64.wrapping_add counter 1#u64) 1#u64))) :=
  ⟨is_free_base_cell_24_refines row col hr hc,
   is_free_base_cell_24_balance_row col hc,
   fun m hm => trace_noise_draw_matches_baseWord inst hash O hO seed counter hcnt m hm,
   fun hnone => trace_noise_draw_double_reject_continues inst hash O hO seed counter hcnt hnone⟩

/-- **Assumption A3 (lazy 8-attempt derivation and schedule discharged; timing premise remains).**
Discharges `MAX_ATTEMPTS = 8`, exact domain-separated lazy derivation matching `Derivation.request`
slot `(i, 0)` for `i ≠ 0`, early stop on the first accepting attempt, immediate abort on fatal
error, and `Err Error.Rejected` (0 proof bytes published) after 8 rejections.

Remaining named premises:
1. Adversary does not observe wall-clock proving time proportional to the winning attempt index
   (conservative eager-vs-lazy RO equivalence is already proved in `lean/P14/`);
2. `HostOracle O` for `aspis_prover.host_hashv`. -/
theorem A3_retry_derivation_reduced (O : Bytes → Block) (hH : HostOracle O)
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
      Result.ok (retryScheduleSpec res 8 0#u8 rfl) :=
  ⟨max_attempts_eq,
   fun i hi => attemptSeed_matches_derivation O master_seed pub stmt x hx0 i hi,
   prove_f5w24_with_master_seed_refines O hH «public» trace master_seed shared1024 shared256
     hs1024 hs256 res hattempt⟩

/-- **Assumption A4 (per-attempt non-durable nonce store pinned; fresh-seed premise remains).**
Proves that a freshly constructed `InMemoryStateOnlyMaskNonceStore` accepts any
`(stmt_digest, mask_nonce)` pair on its first `reserve` call (so per-attempt instantiation inside
`prove_f5w24_attempt` enforces no cross-payment uniqueness), while `StateOnlyHidingContext.encode`
and `pool_v1_private_attempt_binding_with_digest` match `Forest.context` and
`Derivation.bindDomain` / `Derivation.descriptor`.

Remaining named premises:
1. Every payment invocation uses a fresh CSPRNG `master_seed` with no cross-payment replay;
2. `FreshBTreeSetInsertSpec` for Rust `alloc::collections::BTreeSet::insert` on an empty set;
3. `HostOracle O` for `aspis_prover.host_hashv`. -/
theorem A4_nonce_store_reduced (hbt : FreshBTreeSetInsertSpec)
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

/-- **Assumption A5 (fast/scalar oracle equivalence, transcript order, and Merkle hashing
discharged under `SingleOracle O`; external SHA-256 soundness, LogUp poles, and whole-body
composition remain).**
Discharges:
- fast/scalar SHA-256 equivalence for leaf salts (`salt_at_eq_salt_into`) and 8-level binary
  Merkle subtree roots (`reduce_subtree_root_fast_eq_scalar`) under `SingleOracle O`;
- private salted Merkle leaf hashing (`private_leaf_hash_refines`) and prover transcript
  initialization (`transcript_new_refines`);
- LogUp zero-denominator skip check (`quintic_ne_zero_self`, backing `copy_helper_double_pole_skips`).

Remaining named premises:
1. `SingleOracle O`: both C/Rust `aspis_prover.host_hashv` and `speed_kernels::sha256_fast::sha256`
   implement the same FIPS 180-4 SHA-256 function `O`;
2. LogUp denominator pole reconciliation (`build_copy_helper_f5w24` omits `1/pd`, `1/cd` when
   `pd = 0` or `cd = 0`, event probability `≤ 133 / |F| < 2^(-147)` under uniform `χ`);
3. Whole-function composition of `prove_f5w24_attempt` linking the remaining algebraic
   polynomial/FRI interpolation and serialization routines to `Wire.real`. -/
theorem A5_oracle_merkle_poles_reduced (O : Bytes → Block) (hS : SingleOracle O)
    (salt_buf : Array U8 36#usize) (salt_seed : Block) (u : Usize) (hu : u.val < 2^32)
    (hpref : salt_buf.val.take 32 = salt_seed.val)
    (buf : Slice Block) (hbuf : buf.val.length = 256)
    (tag : U8) (payload : Slice U8) (salt sem_state : Block) :
    (∃ d buf',
      f5w24_prover.salt_at f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () salt_seed u =
        Result.ok d ∧
      speed_kernels.sha256_fast.salt_into salt_buf (UScalar.cast .U32 u) = Result.ok (d, buf')) ∧
    (let expected := (merkleLevels O 8 256 buf.val)[0]?.getD zeroBlk
     ∃ buf_fast buf_scalar : Slice Block,
       f5w24_prover.reduce_subtree_root f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
         buf true = Result.ok (expected, buf_fast) ∧
       f5w24_prover.reduce_subtree_root f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
         buf false = Result.ok (expected, buf_scalar) ∧
       buf_fast.val = buf_scalar.val) ∧
    (aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
      f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () tag payload salt =
      Result.ok (O ([16, byte tag] ++ bytes payload.val ++ octets (value salt)))) ∧
    (TranscriptF5.new f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
      sem_state transport.Variant.S2 =
      Result.ok { state := O (transcriptP3Domain ++ [2] ++ octets (value sem_state)), hash := () }) ∧
    (core.cmp.PartialEq.ne.trait_default
      aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
      aspis_core.field.quintic.Quintic.ZERO
      aspis_core.field.quintic.Quintic.ZERO = Result.ok false) :=
  ⟨salt_at_eq_salt_into O hS salt_buf salt_seed u hu hpref,
   reduce_subtree_root_fast_eq_scalar O hS buf hbuf,
   private_leaf_hash_refines f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O
     (host_digest_spec hS.1) tag payload salt,
   transcript_new_refines f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O
     (host_digest_spec hS.1) sem_state,
   quintic_ne_zero_self⟩

#print axioms A1_surface_and_entropy_reduced
#print axioms A2_trace_noise_window_reduced
#print axioms A3_retry_derivation_reduced
#print axioms A4_nonce_store_reduced
#print axioms A5_oracle_merkle_poles_reduced

end
end V2.ProverRefine
