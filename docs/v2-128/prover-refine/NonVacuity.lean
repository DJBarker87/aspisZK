import Sha256
import Assumptions

namespace V2.ProverRefine
open Aeneas Aeneas.Std AspisV2Prover V2.Sound
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest V2.ZK.Hybrid.Lazy.PrivateDraws
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open aspis_statement.pool_v1.f5w24_trace f5w24_prover f5w24_verify f5w24_format
noncomputable section

private def zeroBlkNv : Block := Array.repeat 32#usize 0#u8

/-! ## Non-vacuity instances on real V2-PIN-1 withdrawal data and real FIPS 180-4 SHA-256

Every headline prover-refinement theorem across Parts 1 to 4 is instantiated here on:
- the real FIPS 180-4 SHA-256 oracle `sha256Real` (verified in the Lean kernel in `Sha256.lean`
  against NIST test vectors `""` and `"abc"`, and below against the 64-byte header of the
  pinned V2-PIN-1 withdrawal proof `SPL-withdrawal-fee37-050564c86c33642b.bin`);
- real public bytes from `SPL-withdrawal-fee37-050564c86c33642b.bin` (SHA-256 `9de68aead783...`,
  65,372 bytes, `Variant::S2`): statement digest (bytes `16..48`) and committed record-0
  base-trace Merkle root (bytes `73..105`);
- nonzero master seed `v2MasterSeed = SHA-256("ASPIS-V2-PIN-1-NONVACUITY-SEED")`;
- non-empty multi-step transcript histories, both accepting and rejecting sampler inputs, and
  all three retry-schedule branches (win at attempt 2, fatal abort at attempt 1, all-8 reject).
-/

/-- First 64 bytes of pinned V2-PIN-1 withdrawal proof `SPL-withdrawal-fee37-050564c86c33642b.bin`
(`magic = "ASPIS5BG"`, `variant = 0x02 (S2)`, 32-byte statement digest, header padding). -/
def v2WithdrawalHeader64 : Bytes :=
  [65, 83, 80, 73, 83, 53, 66, 71, 2, 0, 0, 0, 0, 0, 0, 0,
   107, 174, 252, 218, 110, 50, 86, 126, 89, 74, 181, 68, 186, 150, 239, 111,
   209, 92, 14, 164, 209, 135, 92, 113, 117, 186, 173, 86, 69, 212, 55, 207,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Expected FIPS 180-4 SHA-256 digest of `v2WithdrawalHeader64`. -/
def v2WithdrawalHeaderDigestBytes : Bytes :=
  [230, 182, 76, 197, 136, 93, 167, 179, 176, 156, 191, 144, 74, 63, 16, 163,
   185, 215, 196, 124, 232, 238, 195, 142, 157, 242, 244, 242, 116, 39, 129, 239]

/-- Kernel-checked proof that `sha256Real` matches real FIPS 180-4 SHA-256 on the 64-byte
pinned V2 withdrawal header (2-block compression). -/
theorem sha256Real_v2WithdrawalHeader64 :
    Sha256.hashBytes v2WithdrawalHeader64 = v2WithdrawalHeaderDigestBytes := by
  decide +kernel

/-- Real 32-byte V2 withdrawal statement digest (`bytes[16..48]` of
`SPL-withdrawal-fee37-050564c86c33642b.bin`). -/
def v2WithdrawalStmtBytes : Bytes :=
  [107, 174, 252, 218, 110, 50, 86, 126, 89, 74, 181, 68, 186, 150, 239, 111,
   209, 92, 14, 164, 209, 135, 92, 113, 117, 186, 173, 86, 69, 212, 55, 207]

def v2WithdrawalStmtDigest : Block := blockOfBytes v2WithdrawalStmtBytes

/-- Real 32-byte committed base-trace Merkle root (`bytes[73..105]`, record 0 of
`SPL-withdrawal-fee37-050564c86c33642b.bin`). -/
def v2WithdrawalBaseRootBytes : Bytes :=
  [86, 78, 40, 225, 155, 172, 224, 252, 194, 63, 108, 149, 221, 84, 104, 74,
   86, 121, 95, 112, 17, 142, 193, 116, 172, 66, 181, 141, 83, 146, 132, 150]

def v2WithdrawalBaseRoot : Block := blockOfBytes v2WithdrawalBaseRootBytes

/-- Nonzero master seed `SHA-256("ASPIS-V2-PIN-1-NONVACUITY-SEED")`. -/
def v2MasterSeedBytes : Bytes :=
  [86, 184, 116, 21, 99, 107, 214, 57, 62, 131, 72, 228, 91, 250, 10, 41,
   187, 238, 70, 97, 251, 198, 150, 110, 94, 77, 71, 93, 137, 27, 34, 179]

def v2MasterSeed : Block := blockOfBytes v2MasterSeedBytes

/-- Nonzero mask nonce (FIPS 180-4 SHA-256 of `v2WithdrawalHeader64`). -/
def v2MaskNonce : Block := blockOfBytes v2WithdrawalHeaderDigestBytes

/-- All-`0xff` block witnessing the rejection branch of `try_sample_f_uniform`. -/
def allFFBlock : Block := Array.repeat 32#usize 255#u8

/-- Concrete `Digest32 Unit` backed by real FIPS 180-4 `sha256Real` (zero external axioms). -/
def v2RealDigest32 : aspis_core.digest.Digest32 Unit := pureDigest32 sha256Real

theorem v2RealDigest32_spec : DigestSpec v2RealDigest32 () sha256Real :=
  pureDigest32_spec sha256Real

private theorem block_value_bytes_of_bytes (bs : Bytes) (h : bs.length = 32) :
    octets (value (blockOfBytes bs)) = bs := by
  rw [octets_value, bytes_blockOfBytes bs h]

private theorem value_val_eq_sum (b : Block) :
    (value b).val = ∑ i : Fin 32, ((bytes b.val)[i.val]?.getD 0).toNat * 256 ^ i.val := by
  simp only [value, digest, finFunctionFinEquiv_apply, Nat.zero_add]

/-! ### Part 1 non-vacuity: ordinary samplers, mask rejection sampler, seed derivation, trace noise -/

/-- Non-vacuity for `ordinary_sample_f_refines` and `ordinary_sample_g_refines` on real V2
withdrawal digests. -/
theorem nv_ordinary_samplers :
    (∃ q : Quintic,
      ordinary_sample_f v2WithdrawalStmtDigest = Result.ok q ∧
      CanonF q ∧ absF q = RO.reduce sampleBasis (value v2WithdrawalStmtDigest)) ∧
    (∃ g : Decic,
      ordinary_sample_g v2WithdrawalStmtDigest v2WithdrawalBaseRoot = Result.ok g ∧
      CanonG g ∧ absG g =
        algebraMap F G (RO.reduce sampleBasis (value v2WithdrawalStmtDigest)) +
          AdjoinRoot.root (quadratic F) *
            algebraMap F G (RO.reduce sampleBasis (value v2WithdrawalBaseRoot))) :=
  ⟨ordinary_sample_f_refines v2WithdrawalStmtDigest,
   ordinary_sample_g_refines v2WithdrawalStmtDigest v2WithdrawalBaseRoot⟩

/-- Non-vacuity for `try_sample_f_uniform_refines` (both accept on real V2 digest and reject on
`allFFBlock`) and `sample_f_uniform_row_refines` on real FIPS 180-4 SHA-256 at row 7. -/
theorem nv_mask_samplers (hlt : ArrayLtU64Spec) :
    -- Accept branch on real V2 statement digest:
    (∃ q : Quintic,
      try_sample_f_uniform v2WithdrawalStmtDigest = Result.ok (some q) ∧
      CanonF q ∧ absF q = RO.reduce sampleBasis (value v2WithdrawalStmtDigest)) ∧
    -- Reject branch on `allFFBlock` (since `2^256 - 1 ≥ radix - radix % p^5`):
    (try_sample_f_uniform allFFBlock = Result.ok none) ∧
    -- `sample_f_uniform_row` on real SHA-256 oracle `v2RealDigest32` and `v2MasterSeed`, row 7:
    (let b0 := sha256Real (fRowKey0 v2MasterSeed 7#u32)
     let b1 := sha256Real (fRowKey1 v2MasterSeed 7#u32)
     let target := samplePair sampleBasis (value b0, value b1)
     ∃ r : core.result.Result Quintic verifier.Error,
       sample_f_uniform_row v2RealDigest32 () v2MasterSeed 7#u32 = Result.ok r ∧
       (∀ v, target = some v → ∃ q, r = .Ok q ∧ CanonF q ∧ absF q = v) ∧
       (target = none → r = .Err verifier.Error.Semantic)) := by
  have hacc : (value v2WithdrawalStmtDigest).val < radix - radix % p ^ 5 := by
    rw [value_val_eq_sum]
    have hb : bytes v2WithdrawalStmtDigest.val = v2WithdrawalStmtBytes :=
      bytes_blockOfBytes v2WithdrawalStmtBytes (by decide)
    rw [hb]
    -- Split off the MSB (byte 31 = 207) and bound the lower 31 bytes by `256^31 - 1`:
    have hsplit : ∑ i : Fin 32, (v2WithdrawalStmtBytes[i.val]?.getD 0).toNat * 256 ^ i.val =
        (∑ i : Fin 31, (v2WithdrawalStmtBytes[i.val]?.getD 0).toNat * 256 ^ i.val) +
        (v2WithdrawalStmtBytes[31]?.getD 0).toNat * 256 ^ 31 := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hlo : ∑ i : Fin 31, (v2WithdrawalStmtBytes[i.val]?.getD 0).toNat * 256 ^ i.val < 256 ^ 31 := by
      have hle : ∀ n : ℕ, (∀ i : Fin n, (v2WithdrawalStmtBytes[i.val]?.getD 0).toNat ≤ 255) →
          ∑ i : Fin n, (v2WithdrawalStmtBytes[i.val]?.getD 0).toNat * 256 ^ i.val < 256 ^ n := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hbd
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          have h1 := ih (fun i => hbd i.castSucc)
          have h2 := hbd (Fin.last n)
          simp only [Fin.val_last] at h2
          have hmul := Nat.mul_le_mul_right (256 ^ n) h2
          have : 256 ^ (n + 1) = 256 ^ n + 255 * 256 ^ n := by ring
          omega
      exact hle 31 (fun i => by have := (v2WithdrawalStmtBytes[i.val]?.getD 0).toNat_lt; omega)
    have hmsb : (v2WithdrawalStmtBytes[31]?.getD 0).toNat = 207 := by decide
    have hlim : 208 * 256 ^ 31 ≤ radix - radix % p ^ 5 := by
      rw [← uniform_f_limit_eq]; norm_num
    rw [hsplit, hmsb]
    calc (∑ i : Fin 31, (v2WithdrawalStmtBytes[i.val]?.getD 0).toNat * 256 ^ i.val) + 207 * 256 ^ 31
        < 256 ^ 31 + 207 * 256 ^ 31 := Nat.add_lt_add_right hlo _
      _ = 208 * 256 ^ 31 := by ring
      _ ≤ radix - radix % p ^ 5 := hlim
  have hrej : ¬ (value allFFBlock).val < radix - radix % p ^ 5 := by
    rw [value_val_eq_sum]
    have hb : bytes allFFBlock.val = List.replicate 32 (255 : UInt8) := by
      unfold allFFBlock bytes; rw [Array.repeat_val]; rfl
    rw [hb]
    have hsum : ∀ n : ℕ, n ≤ 32 →
        ∑ i : Fin n, ((List.replicate 32 (255 : UInt8))[i.val]?.getD 0).toNat * 256 ^ i.val =
          256 ^ n - 1 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have hget : ((List.replicate 32 (255 : UInt8))[n]?.getD 0).toNat = 255 := by
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]; rfl
        rw [hget]
        have hpos : 1 ≤ 256 ^ n := Nat.one_le_pow n 256 (by omega)
        have hpow : 256 ^ (n + 1) = 256 ^ n + 255 * 256 ^ n := by ring
        omega
    rw [hsum 32 (le_refl 32), ← uniform_f_limit_eq]
    norm_num
  refine ⟨?_, ?_, sample_f_uniform_row_refines v2RealDigest32 () sha256Real v2RealDigest32_spec hlt
    v2MasterSeed 7#u32⟩
  · obtain ⟨o, ho, hcan, hmap⟩ := try_sample_f_uniform_refines hlt v2WithdrawalStmtDigest
    have hd : draw sampleBasis (value v2WithdrawalStmtDigest) =
        some (RO.reduce sampleBasis (value v2WithdrawalStmtDigest)) := by
      unfold draw RO.reduce
      simp [hacc]
    rw [hd] at hmap
    cases o with
    | none => simp at hmap
    | some q =>
      simp only [Option.map_some, Option.some.injEq] at hmap
      exact ⟨q, ho, hcan q rfl, hmap⟩
  · obtain ⟨o, ho, _, hmap⟩ := try_sample_f_uniform_refines hlt allFFBlock
    have hd : draw sampleBasis (value allFFBlock) = none := by
      unfold draw
      simp [hrej]
    rw [hd] at hmap
    cases o with
    | none => exact ho
    | some _ => simp at hmap

/-- Non-vacuity for seed derivation, context encoding, attempt binding, and leaf salts on real
FIPS 180-4 SHA-256 and real V2 withdrawal data. -/
theorem nv_seed_derivation_and_salts :
    let ctx : aspis_core.state_only_hiding.StateOnlyHidingContext :=
      { statement_digest := v2WithdrawalStmtDigest
        mask_nonce := v2MaskNonce
        mask_layout_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
        layout_factor_fingerprint :=
          aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }
    let ctxBytes := [1] ++ v2WithdrawalStmtBytes ++
      (v2WithdrawalHeaderDigestBytes ++ List.ofFn pinnedFingerprints)
    (∃ enc,
      aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1
        v2WithdrawalStmtDigest v2MaskNonce = Result.ok ctx ∧
      aspis_core.state_only_hiding.StateOnlyHidingContext.encode ctx = Result.ok enc ∧
      bytes enc.val = ctxBytes) ∧
    (aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest
      v2RealDigest32 () v2MasterSeed ctx =
      Result.ok (sha256Real (Derivation.bindDomain ++ v2MasterSeedBytes ++
        (ctxBytes ++ Derivation.descriptor)))) ∧
    (f5w24_prover.salt_at v2RealDigest32 () v2MasterSeed 42#usize =
      Result.ok (sha256Real (v2MasterSeedBytes ++ le32 42))) := by
  have hs : octets (value v2WithdrawalStmtDigest) = v2WithdrawalStmtBytes :=
    block_value_bytes_of_bytes v2WithdrawalStmtBytes (by decide)
  have hm : octets (value v2MaskNonce) = v2WithdrawalHeaderDigestBytes :=
    block_value_bytes_of_bytes v2WithdrawalHeaderDigestBytes (by decide)
  have hsd : octets (value v2MasterSeed) = v2MasterSeedBytes :=
    block_value_bytes_of_bytes v2MasterSeedBytes (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have h := context_encode_refines v2WithdrawalStmtDigest v2MaskNonce
    simpa [hs, hm] using h
  · have h := attempt_binding_refines v2RealDigest32 () sha256Real v2RealDigest32_spec
      v2MasterSeed v2WithdrawalStmtDigest v2MaskNonce
    simpa [hs, hm, hsd] using h
  · have h := salt_at_refines v2RealDigest32 () sha256Real v2RealDigest32_spec
      v2MasterSeed 42#usize (by decide)
    simpa [hsd] using h

/-- Expected FIPS 180-4 SHA-256 digest of `traceNoiseKey v2MasterSeed 0`, whose first low-31-bit
word is `1656760713 < 2^31 - 1`, witnessing non-vacuous acceptance of `baseWord` on real SHA-256. -/
def v2TraceNoiseDigest0Bytes : Bytes :=
  [137, 41, 192, 98, 116, 214, 61, 239, 55, 23, 236, 93, 97, 6, 44, 193,
   97, 111, 134, 143, 55, 223, 118, 35, 128, 60, 136, 90, 103, 144, 248, 81]

theorem sha256Real_v2TraceNoiseKey0 :
    Sha256.hashBytes (traceNoiseDomain ++ v2MasterSeedBytes ++ le64 0) = v2TraceNoiseDigest0Bytes := by
  decide +kernel

private theorem limbs32_zero_val (b : Block) :
    ((limbs32 (value b)) 0).val = Payload.word (bytes b.val) 0 := by
  have h : (value b).val = ∑ i : Fin 8, (Payload.word (bytes b.val) (4 * i.val)) * (2^32) ^ i.val := by
    rw [value_val_eq_sum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Payload.word, add_zero]
    ring
  have hlt (i : Fin 8) : Payload.word (bytes b.val) (4 * i.val) < 2^32 := by
    unfold Payload.word
    have h0 := UInt8.toNat_lt ((bytes b.val)[4 * i.val]?.getD 0)
    have h1 := UInt8.toNat_lt ((bytes b.val)[4 * i.val + 1]?.getD 0)
    have h2 := UInt8.toNat_lt ((bytes b.val)[4 * i.val + 2]?.getD 0)
    have h3 := UInt8.toNat_lt ((bytes b.val)[4 * i.val + 3]?.getD 0)
    omega
  let v : Fin 8 → Fin (2^32) := fun i => ⟨Payload.word (bytes b.val) (4 * i.val), hlt i⟩
  have heq : (finFunctionFinEquiv (m := 2^32) (n := 8) v : Digest) = value b := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply]
    exact h.symm
  have hsymm : limbs32 (value b) = v := by
    unfold limbs32
    rw [← heq]
    exact Equiv.symm_apply_apply (finFunctionFinEquiv (m := 2^32) (n := 8)) v
  rw [hsymm]; rfl

/-- Non-vacuity for `is_free_base_cell_24` (free, constrained, and row-1023 balancing cells) AND
`trace_noise_draw_matches_baseWord` on real FIPS 180-4 SHA-256 and `v2MasterSeed` at `counter = 0`,
explicitly returning `absM31 w = (1656760713 : M)` (non-vacuous: `baseWord` actually succeeds!). -/
theorem nv_trace_noise_free_and_draw :
    is_free_base_cell_24 0#usize 24#usize = Result.ok true ∧
    is_free_base_cell_24 0#usize 0#usize = Result.ok false ∧
    is_free_base_cell_24 1023#usize 0#usize = Result.ok true ∧
    (∃ (w : M31) (c' : U64),
      apply_hiding_noise_24.draw v2RealDigest32 () v2MasterSeed 0#u64 = Result.ok (w, c') ∧
      CanonM31 w ∧ absM31 w = (1656760713 : M) ∧ (c'.val = 1 ∨ c'.val = 2)) := by
  have hf_free : is_free_base_cell_24 0#usize 24#usize = Result.ok true := by
    rw [is_free_base_cell_24_refines 0#usize 24#usize (by decide) (by decide)]
    rfl
  have hf_con : is_free_base_cell_24 0#usize 0#usize = Result.ok false := by
    rw [is_free_base_cell_24_refines 0#usize 0#usize (by decide) (by decide)]
    rfl
  have hf_bal : is_free_base_cell_24 1023#usize 0#usize = Result.ok true :=
    is_free_base_cell_24_balance_row 0#usize (by decide)
  have hsd : octets (value v2MasterSeed) = v2MasterSeedBytes :=
    block_value_bytes_of_bytes v2MasterSeedBytes (by decide)
  have hkey0 : traceNoiseKey v2MasterSeed 0 = traceNoiseDomain ++ v2MasterSeedBytes ++ le64 0 := by
    unfold traceNoiseKey; rw [hsd]
  have hb0_bytes : bytes (sha256Real (traceNoiseKey v2MasterSeed 0)).val =
      v2TraceNoiseDigest0Bytes := by
    rw [bytes_sha256Real, hkey0, sha256Real_v2TraceNoiseKey0]
  let b0 := sha256Real (traceNoiseKey v2MasterSeed 0)
  let b1 := sha256Real (traceNoiseKey v2MasterSeed 1)
  let pair : Pair := fun i => if i = 0 then value b0 else value b1
  have hbw : baseWord pair = some (1656760713 : M) := by
    unfold baseWord PrivateDraws.first
    have hu0 : ((unpack pair).1 0).val = 1656760713 := by
      have hlow := PrivateDraws.low pair 0 0
      have h0eq : finProdFinEquiv ((0 : Fin 2), (0 : Fin 8)) = (0 : Fin 16) := by decide
      rw [h0eq] at hlow
      rw [hlow]
      change ((limbs32 (value b0)) 0).val % 2 ^ 31 = 1656760713
      rw [limbs32_zero_val b0]
      change Payload.word (bytes (sha256Real (traceNoiseKey v2MasterSeed 0)).val) 0 % 2 ^ 31 = 1656760713
      rw [hb0_bytes]
      decide
    have hlt : ((unpack pair).1 0).val < 2 ^ 31 - 2 ^ 31 % p := by
      rw [hu0]; unfold p; decide
    have hdraw : draw baseEquiv ((unpack pair).1 0) = some (1656760713 : M) := by
      unfold draw
      simp only [hlt, ↓reduceIte, Option.some.injEq]
      unfold baseEquiv
      have hmod : ((unpack pair).1 0).val % p = 1656760713 := by
        rw [hu0]; unfold p; decide
      have hfin : (⟨((unpack pair).1 0).val % p, Nat.mod_lt _ (by unfold p; decide)⟩ : Fin p) =
          ⟨1656760713, by unfold p; decide⟩ := Fin.ext hmod
      rw [hfin]
      rfl
    rw [hdraw]
    rfl
  refine ⟨hf_free, hf_con, hf_bal, ?_⟩
  exact trace_noise_draw_matches_baseWord v2RealDigest32 () sha256Real v2RealDigest32_spec
    v2MasterSeed 0#u64 (by decide) (1656760713 : M) hbw

/-! ### Part 2 non-vacuity: retry seed derivation, 3 retry-schedule branches, nonce store -/

/-- Non-vacuity for `attemptSeed_matches_derivation`, all three branches of `retryScheduleSpec`
(win at attempt 2, fatal abort at attempt 1, all-8 reject -> `Error.AttemptsExhausted`),
and `in_memory_nonce_store`. -/
theorem nv_retry_schedule_and_nonce_store (hbt : FreshBTreeSetInsertSpec)
    (pub : Derivation.Public)
    (proofBytes : alloc.vec.Vec U8) (ranks : Array Usize 4#usize) :
    (attemptSeed sha256Real v2MasterSeed ⟨3, by decide⟩ =
      sha256Real ((Derivation.request pub (value v2WithdrawalStmtDigest)
        (fun _ => value v2MasterSeed) (⟨3, by decide⟩, 0)).getD [])) ∧
    (retryScheduleSpec
      (fun i : Fin 8 =>
        if i.val < 2 then core.result.Result.Err verifier.Error.Rejected
        else core.result.Result.Ok (proofBytes, ranks))
      8 0#u8 rfl =
      core.result.Result.Ok (proofBytes, ranks, 2#u8)) ∧
    (retryScheduleSpec
      (fun i : Fin 8 =>
        if i.val = 0 then core.result.Result.Err verifier.Error.Rejected
        else if i.val = 1 then core.result.Result.Err verifier.Error.Semantic
        else core.result.Result.Ok (proofBytes, ranks))
      8 0#u8 rfl =
      core.result.Result.Err verifier.Error.Semantic) ∧
    (retryScheduleSpec
      (fun _ : Fin 8 => core.result.Result.Err verifier.Error.Rejected)
      8 0#u8 rfl =
      core.result.Result.Err verifier.Error.AttemptsExhausted) ∧
    (∃ store store',
      aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default =
        Result.ok store ∧
      aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
        store v2WithdrawalStmtDigest v2MaskNonce = Result.ok (true, store')) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact attemptSeed_matches_derivation sha256Real v2MasterSeed pub
      (value v2WithdrawalStmtDigest) (fun _ => value v2MasterSeed) rfl ⟨3, by decide⟩ (by decide)
  · exact retryScheduleSpec_first_ok
      (fun i : Fin 8 =>
        if i.val < 2 then core.result.Result.Err verifier.Error.Rejected
        else core.result.Result.Ok (proofBytes, ranks))
      ⟨2, by decide⟩ proofBytes ranks
      (fun j hj => by simp [hj])
      (by simp)
  · exact retryScheduleSpec_fatal_abort
      (fun i : Fin 8 =>
        if i.val = 0 then core.result.Result.Err verifier.Error.Rejected
        else if i.val = 1 then core.result.Result.Err verifier.Error.Semantic
        else core.result.Result.Ok (proofBytes, ranks))
      ⟨1, by decide⟩ verifier.Error.Semantic
      (by intro h; cases h)
      (fun j hj => by
        have h0 : j.val = 0 := by change j.val < 1 at hj; omega
        simp [h0])
      (by simp)
  · exact retryScheduleSpec_all_rejected
      (fun _ : Fin 8 => core.result.Result.Err verifier.Error.Rejected)
      (fun _ => rfl)
  · exact in_memory_nonce_store_accepts_any_fresh_pair hbt v2WithdrawalStmtDigest v2MaskNonce

/-! ### Part 3 non-vacuity: non-empty transcript chain, real record-0 framing, Merkle & poles -/

/-- Non-vacuity for `ProverTranscript` on a real multi-step non-empty history backed by real
FIPS 180-4 SHA-256:
1. Initialize `TranscriptF5.new` on `v2WithdrawalStmtDigest` (`st0`);
2. Absorb row `0` with real 32-byte committed base-trace root `v2WithdrawalBaseRoot` (`st1`);
3. Sample `F`-challenge at row `31` and `G`-challenge at row `32` from the non-empty state `st1`;
4. Encode record 0 via `encode_record_f5` producing the exact 37-byte record
   `[1, 32, 0, 0, 0] ++ v2WithdrawalBaseRootBytes` matching bytes `68..105` of
   `SPL-withdrawal-fee37-050564c86c33642b.bin`. -/
theorem nv_transcript_nonempty_history :
    let st0 : TranscriptF5 Unit :=
      { state := sha256Real (transcriptP3Domain ++ [2] ++ v2WithdrawalStmtBytes), hash := () }
    let st1 : TranscriptF5 Unit :=
      { state := sha256Real (octets (value st0.state) ++ [0, 160] ++ le32 32 ++ v2WithdrawalBaseRootBytes),
        hash := () }
    let d31 := sha256Real (octets (value st1.state) ++ [0, 191] ++ le32 0)
    let d32 := sha256Real (octets (value st1.state) ++ [0, 192] ++ le32 0)
    (TranscriptF5.new v2RealDigest32 () v2WithdrawalStmtDigest transport.Variant.S2 = Result.ok st0) ∧
    (TranscriptF5.absorb v2RealDigest32 st0 0#u8 (Array.to_slice v2WithdrawalBaseRoot) = Result.ok st1) ∧
    (∃ q : Quintic,
      TranscriptF5.scalar_f v2RealDigest32 st1 31#u8 (Slice.from [] (by decide)) false =
        Result.ok (q, { st1 with state := sha256Real (octets (value d31) ++ [2]) }) ∧
      CanonF q ∧ absF q = RO.reduce sampleBasis (value (sha256Real (octets (value d31) ++ [1])))) ∧
    (∃ g : Decic,
      TranscriptF5.scalar_g v2RealDigest32 st1 32#u8 (Slice.from [] (by decide)) false =
        Result.ok (g, { st1 with state := sha256Real (octets (value d32) ++ [2]) }) ∧
      CanonG g ∧
      absG g =
        algebraMap F G (RO.reduce sampleBasis (value (sha256Real (octets (value d32) ++ [1, 0])))) +
          AdjoinRoot.root (quadratic F) *
            algebraMap F G (RO.reduce sampleBasis (value (sha256Real (octets (value d32) ++ [1, 1]))))) ∧
    (∃ rec : alloc.vec.Vec U8,
      encode_record_f5 4#u8 (Array.to_slice v2WithdrawalBaseRoot) =
        Result.ok (core.result.Result.Ok rec) ∧
      bytes rec.val = [1, 32, 0, 0, 0] ++ v2WithdrawalBaseRootBytes) := by
  have hs : octets (value v2WithdrawalStmtDigest) = v2WithdrawalStmtBytes :=
    block_value_bytes_of_bytes v2WithdrawalStmtBytes (by decide)
  have hr0 : bytes v2WithdrawalBaseRoot.val = v2WithdrawalBaseRootBytes :=
    bytes_blockOfBytes v2WithdrawalBaseRootBytes (by decide)
  have hlen32 : (Array.to_slice v2WithdrawalBaseRoot).val.length = 32 := by
    rw [Array.val_to_slice]; exact v2WithdrawalBaseRoot.property
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [hs] using
      transcript_new_refines v2RealDigest32 () sha256Real v2RealDigest32_spec v2WithdrawalStmtDigest
  · have hab := transcript_absorb_refines v2RealDigest32 sha256Real
      { state := sha256Real (transcriptP3Domain ++ [2] ++ v2WithdrawalStmtBytes), hash := () }
      v2RealDigest32_spec 0#u8 (Array.to_slice v2WithdrawalBaseRoot) (by rw [hlen32]; decide)
    simpa [transcriptAbsorbKey, transcriptFrame, hlen32, Array.val_to_slice, hr0] using hab
  · have hsf := transcript_scalar_f_refines v2RealDigest32 sha256Real
      { state := sha256Real (octets (value (sha256Real (transcriptP3Domain ++ [2] ++ v2WithdrawalStmtBytes))) ++
          [0, 160] ++ le32 32 ++ v2WithdrawalBaseRootBytes), hash := () }
      v2RealDigest32_spec 31#u8 (Slice.from [] (by decide)) (by simp)
    simpa [transcriptAbsorbKey, transcriptFrame, bytes] using hsf
  · have hsg := transcript_scalar_g_refines v2RealDigest32 sha256Real
      { state := sha256Real (octets (value (sha256Real (transcriptP3Domain ++ [2] ++ v2WithdrawalStmtBytes))) ++
          [0, 160] ++ le32 32 ++ v2WithdrawalBaseRootBytes), hash := () }
      v2RealDigest32_spec 32#u8 (Slice.from [] (by decide)) (by simp)
    simpa [transcriptAbsorbKey, transcriptFrame, bytes] using hsg
  · have hsh : row_shape_f5 4#u8 = Result.ok (some (1#u8, 32#usize)) := by
      unfold row_shape_f5; simp; rfl
    have henc := encode_record_f5_refines 4#u8 1#u8 32#usize (Array.to_slice v2WithdrawalBaseRoot)
      hsh (by rw [hlen32]; rfl) (by decide) (by
        have : (37 : ℕ) ≤ Usize.max := by
          cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]
        change 32 + 5 ≤ Usize.max; exact this)
    simpa [Array.val_to_slice, hr0, le32, byte] using henc

/-- Concrete non-trivial 256-leaf subtree built from real V2 withdrawal digests (4 real blocks
cycled across 256 leaves — length 256 proved symbolically without kernel blowup). -/
def v2Subtree256List : List Block :=
  List.ofFn (fun i : Fin 256 =>
    match i.val % 4 with
    | 0 => v2WithdrawalStmtDigest
    | 1 => v2WithdrawalBaseRoot
    | 2 => v2MasterSeed
    | _ => v2MaskNonce)

theorem v2Subtree256List_length : v2Subtree256List.length = 256 :=
  List.length_ofFn

def v2Subtree256 : Slice Block :=
  Slice.from v2Subtree256List (by
    rw [v2Subtree256List_length]
    cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits])

/-- Non-vacuity for `ProverMerkle` and `Assumptions` A5 on real V2 withdrawal data and real
FIPS 180-4 SHA-256 (`sha256Real`). -/
theorem nv_merkle_and_assumptions (hS : SingleOracle sha256Real) :
    (aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
      v2RealDigest32 () 126#u8 (Array.to_slice v2WithdrawalBaseRoot) v2MaskNonce =
      Result.ok (sha256Real ([16, 126] ++ v2WithdrawalBaseRootBytes ++ v2WithdrawalHeaderDigestBytes))) ∧
    (let expected := (merkleLevels sha256Real 8 256 v2Subtree256.val)[0]?.getD zeroBlkNv
     ∃ buf_fast buf_scalar : Slice Block,
       f5w24_prover.reduce_subtree_root f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
         v2Subtree256 true = Result.ok (expected, buf_fast) ∧
       f5w24_prover.reduce_subtree_root f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 ()
         v2Subtree256 false = Result.ok (expected, buf_scalar) ∧
       buf_fast.val = buf_scalar.val) ∧
    (core.cmp.PartialEq.ne.trait_default
      aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
      aspis_core.field.quintic.Quintic.ZERO
      aspis_core.field.quintic.Quintic.ZERO = Result.ok false) := by
  have hr0 : bytes v2WithdrawalBaseRoot.val = v2WithdrawalBaseRootBytes :=
    bytes_blockOfBytes v2WithdrawalBaseRootBytes (by decide)
  have hm : octets (value v2MaskNonce) = v2WithdrawalHeaderDigestBytes :=
    block_value_bytes_of_bytes v2WithdrawalHeaderDigestBytes (by decide)
  have hlen : v2Subtree256.val.length = 256 := by
    change (Slice.from v2Subtree256List _).val.length = 256
    simp [v2Subtree256List_length]
  refine ⟨?_, ?_, quintic_ne_zero_self⟩
  · simpa [Array.val_to_slice, hr0, hm, byte] using
      private_leaf_hash_refines v2RealDigest32 () sha256Real v2RealDigest32_spec
        126#u8 (Array.to_slice v2WithdrawalBaseRoot) v2MaskNonce
  · exact reduce_subtree_root_fast_eq_scalar sha256Real hS v2Subtree256 hlen

#print axioms sha256Real_v2WithdrawalHeader64
#print axioms sha256Real_v2TraceNoiseKey0
#print axioms nv_ordinary_samplers
#print axioms nv_mask_samplers
#print axioms nv_seed_derivation_and_salts
#print axioms nv_trace_noise_free_and_draw
#print axioms nv_retry_schedule_and_nonce_store
#print axioms nv_transcript_nonempty_history
#print axioms nv_merkle_and_assumptions

end
end V2.ProverRefine
