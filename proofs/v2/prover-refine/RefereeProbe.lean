import Audit
import Sha256
import NonVacuity
import Assumptions

namespace V2.ProverRefine.Referee
open Aeneas Aeneas.Std AspisV2Prover V2.Sound
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine

/-! ## Independent Referee Probes for `docs/v2-128/prover-refine/`

Machine-checked probes auditing:
1. FIPS 180-4 conformance of `Sha256.hashBytes` on 56-byte inputs (official NIST 2-block test
   vector and Aspis V2's 56-byte retry seed input);
2. `SingleOracle` insensitivity to non-SHA-256 oracles (constant-zero oracle);
3. Running-counter advance (`counter = 0 -> 1`) in `apply_hiding_noise_24.draw` vs
   `P9/Expanders.lean`'s fixed `2*j + b` schedule;
4. Exact target & error-variant checks (`aspis_core.field.{quintic,decic}`, `Error.Semantic`,
   `Error.AttemptsExhausted`);
5. Exact rational arithmetic for the `2^-496` trace-noise tail and campaign-scaled `133 / |F|`
   LogUp pole bound relative to `2^-130` and `2^-128`.
-/

/-! ### 1. FIPS 180-4 padding bug in `Sha256.lean` on `length % 64 ∈ [56, 63]` -/

/-- Official NIST FIPS 180-4 two-block test vector (56 bytes):
`"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"`. -/
def nist56Input : Bytes :=
  "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8.data.toList

/-- Official NIST FIPS 180-4 SHA-256 digest of `nist56Input`:
`248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1`. -/
def nist56Expected : Bytes :=
  [36, 141, 106, 97, 210, 6, 56, 184, 229, 192, 38, 147, 12, 62, 96, 57,
   163, 60, 228, 89, 100, 255, 33, 103, 246, 236, 237, 212, 25, 219, 6, 193]

theorem nist56Input_length : nist56Input.length = 56 := by decide +kernel

/-- Refutation: `Sha256.hashBytes` disagrees with FIPS 180-4 on the official 56-byte NIST test
vector because `55 - (msg.length % 64)` underflows to `0` in `Nat` subtraction. -/
theorem referee_sha256_fails_nist56 :
    Sha256.hashBytes nist56Input ≠ nist56Expected := by
  decide +kernel

/-- Aspis V2's 56-byte retry seed input at attempt 3 (`NonVacuity.lean:345`):
`"UNPROVED:V2:F5W24:RETRY" || v2MasterSeedBytes || [3]`. -/
def aspisRetry3Input : Bytes :=
  V2.ZK.Hybrid.Lazy.Forest.Derivation.retry ++ v2MasterSeedBytes ++ [3]

/-- True FIPS 180-4 SHA-256 digest of `aspisRetry3Input` (computed via `hashlib.sha256`). -/
def aspisRetry3Expected : Bytes :=
  [49, 35, 38, 142, 88, 13, 199, 199, 170, 96, 16, 212, 249, 84, 222, 46,
   168, 18, 18, 83, 6, 175, 55, 227, 247, 197, 98, 154, 153, 226, 196, 192]

theorem aspisRetry3Input_length : aspisRetry3Input.length = 56 := by decide +kernel

/-- Refutation: `Sha256.hashBytes` disagrees with FIPS 180-4 on Aspis V2's own 56-byte retry
seed input used in `NonVacuity.lean`. -/
theorem referee_sha256_fails_aspis_retry56 :
    Sha256.hashBytes aspisRetry3Input ≠ aspisRetry3Expected := by
  decide +kernel

/-! ### 2. `SingleOracle` does not constrain `O` to FIPS 180-4 SHA-256 -/

def constZeroOracle : Bytes → Block := fun _ => Array.repeat 32#usize 0#u8

/-- Under `SingleOracle constZeroOracle`, `reduce_subtree_root_fast_eq_scalar` and
`salt_at_eq_salt_into` hold for the constant-zero oracle, showing `SingleOracle O` is purely an
equality/typing wrapper around two opaque axioms and says nothing about SHA-256 itself. -/
theorem referee_single_oracle_accepts_const_zero (hS : SingleOracle constZeroOracle)
    (salt_buf : Array U8 36#usize) (salt_seed : Block) (u : Usize) (hu : u.val < 2^32)
    (hpref : salt_buf.val.take 32 = salt_seed.val)
    (buf : Slice Block) (hbuf : buf.val.length = 256) :
    (∃ d buf',
      f5w24_prover.salt_at f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () salt_seed u =
        Result.ok d ∧
      speed_kernels.sha256_fast.salt_into salt_buf (UScalar.cast .U32 u) = Result.ok (d, buf') ∧
      d = Array.repeat 32#usize 0#u8) ∧
    (∃ buf_fast buf_scalar : Slice Block,
      f5w24_prover.reduce_subtree_root f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
        buf true = Result.ok (Array.repeat 32#usize 0#u8, buf_fast) ∧
      f5w24_prover.reduce_subtree_root f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
        buf false = Result.ok (Array.repeat 32#usize 0#u8, buf_scalar)) := by
  constructor
  · have h1 := salt_at_refines f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
      constZeroOracle (host_digest_spec hS.1) salt_seed u hu
    obtain ⟨buf', h2, _⟩ := salt_into_refines constZeroOracle hS.2 salt_buf salt_seed (UScalar.cast .U32 u) hpref
    exact ⟨Array.repeat 32#usize 0#u8, buf', h1, h2, rfl⟩
  · obtain ⟨bf, bs, hf, hs, _⟩ := reduce_subtree_root_fast_eq_scalar constZeroOracle hS buf hbuf
    have hexp : ∀ z : Block, (merkleLevels constZeroOracle 8 256 buf.val)[0]?.getD z =
        Array.repeat 32#usize 0#u8 := by
      intro z
      simp [merkleLevels, merkleStepList, merkleNode, constZeroOracle]
    rw [hexp] at hf hs
    exact ⟨bf, bs, hf, hs⟩

/-! ### 3. Running-counter step in `apply_hiding_noise_24.draw` vs `P9/Expanders.lean` -/

/-- On real FIPS 180-4 SHA-256 (`v2RealDigest32`) and `v2MasterSeed` at `counter = 0`,
`apply_hiding_noise_24.draw` advances the running counter to `1` (not `2`), confirming that cell 1
in Rust hashes `counter = 1` whereas `P9/Expanders.lean` assigns `counter = 2` to cell 1. -/
theorem referee_trace_noise_counter_advances_to_one :
    aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw v2RealDigest32 ()
      v2MasterSeed 0#u64 = Result.ok (1656760713#u32, 1#u64) := by
  have hblk : v2RealDigest32.digest () (Array.to_slice (Array.make 3#usize [
      Array.to_slice (Array.make 29#usize [
        85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
        50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 84#u8, 82#u8,
        65#u8, 67#u8, 69#u8, 45#u8, 78#u8, 79#u8, 73#u8, 83#u8, 69#u8]),
      Array.to_slice v2MasterSeed,
      Array.to_slice (core.num.U64.to_le_bytes 0#u64)])) =
      Result.ok (blockOfBytes v2TraceNoiseDigest0Bytes) := by
    have hms : bytes v2MasterSeed.val = v2MasterSeedBytes :=
      bytes_blockOfBytes v2MasterSeedBytes (by decide)
    have hkey : keyBytes (Array.to_slice (Array.make 3#usize [
        Array.to_slice (Array.make 29#usize [
          85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
          50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 84#u8, 82#u8,
          65#u8, 67#u8, 69#u8, 45#u8, 78#u8, 79#u8, 73#u8, 83#u8, 69#u8]),
        Array.to_slice v2MasterSeed,
        Array.to_slice (core.num.U64.to_le_bytes 0#u64)])) =
        traceNoiseDomain ++ v2MasterSeedBytes ++ le64 0 := by
      rw [key_three, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, hms, u64_word_bytes]
      have hd : bytes (Array.make 29#usize [
          85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
          50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 84#u8, 82#u8,
          65#u8, 67#u8, 69#u8, 45#u8, 78#u8, 79#u8, 73#u8, 83#u8, 69#u8]).val =
          traceNoiseDomain := by unfold traceNoiseDomain; decide
      rw [hd]; rfl
    change Result.ok (sha256Real (keyBytes _)) = _
    rw [hkey]
    unfold sha256Real
    rw [sha256Real_v2TraceNoiseKey0]
  have hscan : aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0
      (blockOfBytes v2TraceNoiseDigest0Bytes) 0#usize aspis_core.field.P =
      Result.ok 1656760713#u32 := by
    have h04 : (Usize.wrapping_mul 4#usize 0#usize).val = 0 := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; rfl
    have h4v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize 0#usize) 4#usize).val = 4 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def, h04]
      have hmax : (4 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by simpa using hmax)
    have h1v : (Usize.wrapping_add 0#usize 1#usize).val = 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def]
      have hmax : (1 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by simpa using hmax)
    have h1eq : Usize.wrapping_add 0#usize 1#usize = 1#usize := UScalar.val_eq_imp _ _ h1v
    have h32 : (32#usize).val = 32 := rfl
    have h4 : (4#usize).val = 4 := rfl
    obtain ⟨a, ha_ok, ha_val⟩ := slice_range_try_from (m := 4#usize)
      (blockOfBytes v2TraceNoiseDigest0Bytes)
      (Usize.wrapping_mul 4#usize 0#usize)
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize 0#usize) 4#usize)
      (by omega) (by omega) (by omega)
    have ha_word : (core.num.U32.from_le_bytes a &&& 2147483647#u32) = 1656760713#u32 := by
      apply UScalar.val_eq_imp
      have hand : (core.num.U32.from_le_bytes a &&& 2147483647#u32).val =
          (core.num.U32.from_le_bytes a).val % 2 ^ 31 := by
        have hbv : ∀ x y : U32, (x &&& y).val = x.val &&& y.val := fun x y => by
          change (x.bv &&& y.bv).toNat = x.bv.toNat &&& y.bv.toNat
          exact BitVec.toNat_and x.bv y.bv
        rw [hbv]
        exact Nat.and_two_pow_sub_one_eq_mod _ 31
      rw [hand, codec_u32_from_le_bytes, ha_val, h04, h4]
      have hba : bytes (((blockOfBytes v2TraceNoiseDigest0Bytes).val.drop 0).take 4) =
          v2TraceNoiseDigest0Bytes.take 4 := by
        simp only [List.drop_zero, bytes, List.map_take]
        rw [← bytes, bytes_blockOfBytes v2TraceNoiseDigest0Bytes (by decide)]
      rw [hba]
      decide
    unfold aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0
    rw [loop]
    dsimp only
    have hb0 : aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0.body
        (blockOfBytes v2TraceNoiseDigest0Bytes) 0#usize aspis_core.field.P =
        Result.ok (ControlFlow.cont (1#usize, 1656760713#u32)) := by
      unfold aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0.body
      simp only [show (0#usize : Usize) < 8#usize from by decide, ↓reduceIte, bind_lift]
      have hbind : (do
          let s ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice U8))
            (blockOfBytes v2TraceNoiseDigest0Bytes)
            { start := Usize.wrapping_mul 4#usize 0#usize,
              «end» := Usize.wrapping_add (Usize.wrapping_mul 4#usize 0#usize) 4#usize }
          let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
          let a1 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
          Result.ok (@ControlFlow.cont (Usize × U32) U32
            (Usize.wrapping_add 0#usize 1#usize, core.num.U32.from_le_bytes a1 &&& 2147483647#u32))) =
        (do
          let a1 ← (do
            let s ← core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice U8))
              (blockOfBytes v2TraceNoiseDigest0Bytes)
              { start := Usize.wrapping_mul 4#usize 0#usize,
                «end» := Usize.wrapping_add (Usize.wrapping_mul 4#usize 0#usize) 4#usize }
            let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
            core.result.Result.unwrap core.fmt.DebugTryFromSliceError r)
          Result.ok (@ControlFlow.cont (Usize × U32) U32
            (Usize.wrapping_add 0#usize 1#usize, core.num.U32.from_le_bytes a1 &&& 2147483647#u32))) := by
        simp; rfl
      change (do
          let s ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice U8))
            (blockOfBytes v2TraceNoiseDigest0Bytes)
            { start := Usize.wrapping_mul 4#usize 0#usize,
              «end» := Usize.wrapping_add (Usize.wrapping_mul 4#usize 0#usize) 4#usize }
          let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
          let a1 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
          Result.ok (@ControlFlow.cont (Usize × U32) U32
            (Usize.wrapping_add 0#usize 1#usize, core.num.U32.from_le_bytes a1 &&& 2147483647#u32))) = _
      rw [hbind, ha_ok, bind_ok, h1eq, ha_word]
    rw [hb0, bind_ok]
    dsimp only
    rw [loop]
    dsimp only
    have hb1 : aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0.body
        (blockOfBytes v2TraceNoiseDigest0Bytes) 1#usize 1656760713#u32 =
        Result.ok (ControlFlow.done 1656760713#u32) := by
      unfold aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0.body
      have hne : (1656760713#u32 : U32) ≠ aspis_core.field.P := by
        unfold aspis_core.field.P; decide
      simp [show (1#usize : Usize) < 8#usize from by decide, hne]
    rw [hb1, bind_ok]
  unfold aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw
    aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0
  rw [loop]
  unfold aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0.body
  simp only [bind_lift, hblk, bind_ok, hscan]
  have hlt : (1656760713#u32 : U32) < aspis_core.field.P := by
    change (1656760713#u32).val < aspis_core.field.P.val; rw [emitted_P_val]; unfold p; decide
  have h1 : U64.wrapping_add 0#u64 1#u64 = 1#u64 := by decide
  simp [hlt, h1]

/-! ### 4. Direct target & error-variant checks (Check 1 & Check 3) -/

/-- Confirms `ordinary_sample_f_refines` targets `aspis_core.field.quintic.ordinary_sample_f`
(not `f5w24_verify.ordinary_sample_f`), and `ordinary_sample_g_refines` targets
`aspis_core.field.decic.ordinary_sample_g`. -/
theorem referee_ordinary_sample_targets (b0 b1 : Block) :
    (∃ t, AspisV2Prover.aspis_core.field.quintic.ordinary_sample_f b0 = Result.ok t ∧
      CanonF t ∧ absF t = RO.reduce sampleBasis (value b0)) ∧
    (∃ g, AspisV2Prover.aspis_core.field.decic.ordinary_sample_g b0 b1 = Result.ok g ∧
      CanonG g ∧ absG g =
        algebraMap F G (RO.reduce sampleBasis (value b0)) +
          AdjoinRoot.root (quadratic F) * algebraMap F G (RO.reduce sampleBasis (value b1))) :=
  ⟨ordinary_sample_f_refines b0, ordinary_sample_g_refines b0 b1⟩

/-- Confirms non-`S2` variants (`D` and `S1`) return `Err verifier.Error.Semantic`
(not `Error.UnsupportedVariant` as stated in `PROVER-REFINE.md:47`). -/
theorem referee_non_s2_returns_semantic
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (master_seed : Block) :
    f5w24_prover.prove_f5w24_with_master_seed «public» trace transport.Variant.D master_seed =
      Result.ok (core.result.Result.Err verifier.Error.Semantic) ∧
    f5w24_prover.prove_f5w24_with_master_seed «public» trace transport.Variant.S1 master_seed =
      Result.ok (core.result.Result.Err verifier.Error.Semantic) :=
  ⟨prove_f5w24_with_master_seed_rejects_non_s2 «public» trace transport.Variant.D
     (fun h => by cases h) master_seed,
   prove_f5w24_with_master_seed_rejects_non_s2 «public» trace transport.Variant.S1
     (fun h => by cases h) master_seed⟩

/-- Confirms all-8 rejection in `A3_retry_derivation_reduced` returns `Err Error.AttemptsExhausted`
(not `Err Error.Rejected` as stated in `Assumptions.lean:119`). -/
theorem referee_A3_all_rejected_exhausted (O : Bytes → Block) (hH : HostOracle O)
    («public» : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (master_seed : Block) (pub : V2.ZK.Hybrid.Lazy.Forest.Derivation.Public)
    (stmt : Digest) (x : V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape) (hx0 : x 0 = value master_seed)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hs1024 : f5w24_prover.SharedLoPoints.new f5w24_prover.STREAM_BLOCK =
      Result.ok (core.result.Result.Ok shared1024))
    (hs256 : (do
        let i ← f5w24_prover.SUBTREE_LEAVES
        f5w24_prover.SharedLoPoints.new i) =
      Result.ok (core.result.Result.Ok shared256))
    (hattempt : ∀ i : Fin 8,
      f5w24_prover.prove_f5w24_attempt f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
        «public» trace shared1024 shared256 () (attemptSeed O master_seed i) =
      Result.ok (core.result.Result.Err verifier.Error.Rejected)) :
    f5w24_prover.prove_f5w24_with_master_seed «public» trace transport.Variant.S2 master_seed =
      Result.ok (core.result.Result.Err verifier.Error.AttemptsExhausted) := by
  have h := (A3_retry_derivation_reduced O hH «public» trace master_seed pub stmt x hx0
    shared1024 shared256 hs1024 hs256
    (fun _ => core.result.Result.Err verifier.Error.Rejected) hattempt).2.2
  rw [retryScheduleSpec_all_rejected _ (fun _ => rfl)] at h
  exact h

/-! ### 5. Exact rational bounds for Check 4 (`2^-496` tail vs `< 2^-147` LogUp pole) -/

/-- Charging `133 / |F|` per single challenge across `n = 2^20` payments ALREADY exceeds `2^-128`,
even for 1 helper and 1 attempt; across 2 helpers and 8 attempts it exceeds `2^-124`. -/
theorem referee_pole_campaign_breaks_128_bits :
    (1 : ℝ) / (2 : ℝ)^128 < (2^20 : ℝ) * (133 : ℝ) / ((2^31 - 1 : ℝ)^5) ∧
    (1 : ℝ) / (2 : ℝ)^124 < (2^20 : ℝ) * 16 * (133 : ℝ) / ((2^31 - 1 : ℝ)^5) := by
  constructor <;> norm_num

set_option exponentiation.threshold 512 in
/-- By contrast, charging the `2^-496`-per-cell trace-noise tail across all `8,250` cells,
`8` attempts, and `2^20` payments adds less than `2^-459`, leaving `campaignBound` below
`620901 / 10^45` (`< 2^-130`, `130.242762` bits unchanged). -/
theorem referee_trace_tail_preserves_130_bits :
    (2^20 : ℝ) * 8 * 8250 / (2 : ℝ)^496 < (1 : ℝ) / (2 : ℝ)^459 ∧
    (6209003839650003 : ℝ) / (10 : ℝ)^55 + (2^20 : ℝ) * 8 * 8250 / (2 : ℝ)^496 <
      (620901 : ℝ) / (10 : ℝ)^45 ∧
    (620901 : ℝ) / (10 : ℝ)^45 < (1 : ℝ) / (2 : ℝ)^130 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

#print axioms referee_sha256_fails_nist56
#print axioms referee_sha256_fails_aspis_retry56
#print axioms referee_single_oracle_accepts_const_zero
#print axioms referee_trace_noise_counter_advances_to_one
#print axioms referee_ordinary_sample_targets
#print axioms referee_non_s2_returns_semantic
#print axioms referee_A3_all_rejected_exhausted
#print axioms referee_pole_campaign_breaks_128_bits
#print axioms referee_trace_tail_preserves_130_bits

end V2.ProverRefine.Referee
