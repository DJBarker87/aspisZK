import PlatformWord
import R2LS8Payload
import AspisHonestStoredRun
import AspisRRKS23Auth
import AspisRRObligationConcreteGrammar

/-!
# Deliverable (3): The Publication Link (`CpLinkPublication`)

Formally compares the publication of `attemptCode21` / emitted `prover.prove_masked_attempt_timed_with_digest`
(`R2LS8Payload.compactProofBytesOfPublication`, `ProverAspis.compact.PROOF_BYTES`) against G32's
`wAttemptFull` (`AspisRefine.HonestStoredRun.stored`, `AspisRefine.HonestConcreteFullG32`).

## Top Finding — Exact Divergences Between `attemptCode21` / Emitted Rust Prover and G32 `wAttemptFull`

The two programs **do NOT produce the same publication**; they differ at **three exact locations**:

1. **Wire format, multiproof layout, and Stage-D final sumcheck (WHICH VALUES ARE PUBLISHED)**:
   - **Emitted Rust prover (`crates/aspis-r1-cost-probe/src/prover.rs:465-518`, `compact.rs:50-54`) /
     `attemptCode21` (`assemble8` + `R2LS8Payload.compactPayload`)**: stops at transcript row 32
     (`let _rho = t.scalar_k(32, &[]);`, `prover.rs:465`), never executes rows 33–39, and emits a
     **57,607-byte** compact proof (`compact::PROOF_BYTES = 57607`):
     - `10,055` B front (`8` B magic `"R1P3CB18"` + `8` B variant S2 + `7,015` B compact semantic
       rows 0..26 + `464` B compact `y1` + `32` B inactive + `224` B round0 + `32` B folded root +
       `224` B round1 + `2,048` B final = `10,055` B),
     - `18,304` B query openings (`22 × 832` B),
     - `29,248` B **6 split Batch A/B multiproof node slots** `[146, 146, 128, 172, 172, 150] × 32`,
     - **NO Stage-D certificate** (rows 33–39 not run).
   - **G32 `wAttemptFull` (`AspisHonestConcreteFullCoreG32.lean:258-322`, `AspisHonestStoredRun.lean:24-39`)**:
     executes **8 extra transcript rows 33–39** (`row 33` claims + `finalRowsProg pub F U 34 6 P34`
     computing `pairs : Fin 6 → HonestCertificate.Pair`), and publishes `Input := ⟨pub, pf, p.wire⟩`
     where `pf` is a **40-row** transcript and `p.wire = HonestStoredRun.stored ...` is **55,815 bytes**:
     - `10,055` B front (`HonestStoredProof.front`),
     - `18,304` B query openings (`HonestPackedOpenings.region`),
     - `27,072` B **3 merged multiproof node slots** `[296, 296, 254] × 32`,
     - `384` B **Stage-D certificate** (`HonestCertificate.certificate pairs`).
   - Proved below: `57,607 ≠ 55,815` (`emitted_compact_length_ne_wAttemptFull_stored_length`), a
     1,792-byte structural difference. In Rust, transforming the 57,607-byte compact proof into the
     55,815-byte Stage-D-certified `one_tx` wire is performed **downstream** by `one_tx::pack`
     (`crates/aspis-r1-cost-probe/src/one_tx.rs`, cf. `PvFinalPackVerify.lean`), NOT inside
     `prover.prove_masked_attempt_timed_with_digest`. G32's `wAttemptFull` fuses compact proving and
     `one_tx::pack` into a single program, and `Accepts` verifies the 55,815-byte `one_tx` wire.

2. **Order of oracle draws, mask/salt derivation, and nonce reservation (`F-W15-2`)**:
   - `attemptCode21` (`preludeProgram14m`) / emitted `prover.rs:247-340` queries `H` for
     `statement`, `precommit`, reserves `(digest, nonce)` in `Store`, and derives all masks, `d`,
     and `3 × 262,144` leaf salts via `H` (`maskSeed`, `expand false` [21,345 draws], `sourceSeed`,
     `attemptBinding`, `dSeed`, `expand true` [4,096 draws], `salt`).
   - G32 `wAttemptFull` queries `H` only for `statement` and `precommit` (`prefixProg`), never
     touches `Store`, and receives `(maskNonce, m, gCol, dRaw, padDraws, salts)` directly from an
     abstract `slicer : CoinSlicer` with abstract `ms : MaskSamplers` exhaustion booleans.

3. **Payment input representation**:
   - `attemptCode21` / emitted prover operates on `(c.payment, c.compiled)` with `I3.CompileReturn32`.
   - G32 `wAttemptFull` operates on `(pub, w)` with `WalletHonest20 x w` and constructs the trace
     algebraically (`honestTrace`, `rustMaskedTrace`, `balancedD`, `samplePad`).

## What DOES Match on `pin3`
- Merkle node domain separator agrees identically (`node_separator_agrees`: 66-byte
  `[0x12] ++ bytes l ++ [0xFF] ++ bytes r`).
- All-slots pole check (`helperClearAllSlots23` vs `RefusedPoleTest`), round-9 early guards,
  and post-row-32 guards (`traceGuard`, `guard4`, `NonDegenerateCheck`) match.
- The front (`10,055` B) and query-openings (`18,304` B) section sizes (`28,359` B total) agree.

32-bit compliant: uses `PlatformWord.lt_usize_pow`, no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open PVSim.Causal
open PTOP.R2L.S8
open AspisR1 AspisR1.OraclePortCompactDraft SemanticCoefficientCodec
open MixedLeafEncoding FoldedLeafCodec
open AspisRefine AspisRefine.HonestStoredRun AspisRefine.HonestCertificate

/-! ## 1. Emitted Compact Proof Length = 57,607 Bytes (32-Bit Unconditional) -/

/-- Unconditional (32-bit and 64-bit) evaluation of `ProverAspis.compact.PROOF_BYTES` = 57,607. -/
theorem compact_proof_bytes_eq_57607 :
    ∃ r : Usize, compact.PROOF_BYTES = ok r ∧ r.val = 57607 := by
  have h1 : (1#usize).val = 1 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have h10 : (10#usize).val = 10 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h22 : (22#usize).val = 22 := rfl
  have h28 : (28#usize).val = 28 := rfl
  have h29 : (29#usize).val = 29 := rfl
  have h32 : (32#usize).val = 32 := rfl
  have h64 : (64#usize).val = 64 := rfl
  have h87 : (87#usize).val = 87 := rfl
  have h128 : (128#usize).val = 128 := rfl
  have h146 : (146#usize).val = 146 := rfl
  have h150 : (150#usize).val = 150 := rfl
  have h172 : (172#usize).val = 172 := rfl
  have h224 : (224#usize).val = 224 := rfl
  have h480 : (480#usize).val = 480 := rfl
  have h12903 : (12903#usize).val = 12903 := rfl
  have hsem_cv : ∃ r : Usize, compact.SEMANTIC_COMPACT_VALUES = ok r ∧ r.val = 426 := by
    unfold compact.SEMANTIC_COMPACT_VALUES
    obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_mul_ok 10#usize 28#usize (by rw [h10, h28]; omega)
    rw [h10, h28] at hr1v
    obtain ⟨r2, hr2, hr2v⟩ := PlatformWord.usize_add_ok 1#usize r1 (by omega)
    obtain ⟨r3, hr3, hr3v⟩ := PlatformWord.usize_add_ok 87#usize 29#usize (by omega)
    obtain ⟨r4, hr4, hr4v⟩ := PlatformWord.usize_add_ok r2 r3 (by omega)
    obtain ⟨r5, hr5, hr5v⟩ := PlatformWord.usize_add_ok r4 29#usize (by omega)
    exact ⟨r5, by simp only [hr1, bind_ok, hr2, hr3, hr4, hr5], by omega⟩
  obtain ⟨r_scv, h_scv, h_scv_v⟩ := hsem_cv
  have hlog_sem : ∃ r : Usize, compact.LOGICAL_SEMANTIC = ok r ∧ r.val = 13831 := by
    unfold compact.LOGICAL_SEMANTIC verifier.SEMANTIC_BYTES
    obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_mul_ok 29#usize 32#usize (by rw [h29, h32]; omega)
    rw [h29, h32] at hr1v
    obtain ⟨r2, hr2, hr2v⟩ := PlatformWord.usize_add_ok 12903#usize r1 (by omega)
    exact ⟨r2, by simp only [hr1, bind_ok, hr2], by omega⟩
  obtain ⟨r_ls, h_ls, h_ls_v⟩ := hlog_sem
  have hcomp_sem : ∃ r : Usize, compact.COMPACT_SEMANTIC = ok r ∧ r.val = 7015 := by
    unfold compact.COMPACT_SEMANTIC
    obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_mul_ok 16#usize r_scv (by rw [h16, h_scv_v]; omega)
    rw [h16, h_scv_v] at hr1v
    obtain ⟨r2, hr2, hr2v⟩ := PlatformWord.usize_sub_ok r_ls r1 (by omega)
    exact ⟨r2, by simp only [h_scv, bind_ok, hr1, h_ls, hr2], by omega⟩
  obtain ⟨r_cs, h_cs, h_cs_v⟩ := hcomp_sem
  have hoff_y1 : ∃ r : Usize, compact.OFF_Y1 = ok r ∧ r.val = 7031 := by
    unfold compact.OFF_Y1 compact.OFF_SEMANTIC compact.HEADER
    obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_add_ok 16#usize r_cs (by omega)
    exact ⟨r1, by simp only [h_cs, bind_ok, hr1], by omega⟩
  obtain ⟨r_oy1, h_oy1, h_oy1_v⟩ := hoff_y1
  have hcy1 : ∃ r : Usize, compact.COMPACT_Y1 = ok r ∧ r.val = 464 := by
    unfold compact.COMPACT_Y1
    obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_mul_ok 29#usize 16#usize (by rw [h29, h16]; omega)
    rw [h29, h16] at hr1v
    exact ⟨r1, hr1, by omega⟩
  obtain ⟨r_cy1, h_cy1, h_cy1_v⟩ := hcy1
  have hoff_op : ∃ r : Usize, compact.OFF_OPENINGS = ok r ∧ r.val = 10055 := by
    unfold compact.OFF_OPENINGS compact.OFF_FINAL compact.OFF_ROUND1 compact.OFF_FOLDED_ROOT
      compact.OFF_ROUND0 compact.OFF_INACTIVE compact.FINAL_LEN
    obtain ⟨rf, hrf, hrfv⟩ := PlatformWord.usize_mul_ok 64#usize 32#usize (by rw [h64, h32]; omega)
    rw [h64, h32] at hrfv
    obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_add_ok r_oy1 r_cy1 (by omega)
    obtain ⟨r2, hr2, hr2v⟩ := PlatformWord.usize_add_ok r1 32#usize (by omega)
    obtain ⟨r3, hr3, hr3v⟩ := PlatformWord.usize_add_ok r2 224#usize (by omega)
    obtain ⟨r4, hr4, hr4v⟩ := PlatformWord.usize_add_ok r3 32#usize (by omega)
    obtain ⟨r5, hr5, hr5v⟩ := PlatformWord.usize_add_ok r4 224#usize (by omega)
    obtain ⟨r6, hr6, hr6v⟩ := PlatformWord.usize_add_ok r5 rf (by omega)
    exact ⟨r6, by simp only [hrf, bind_ok, h_oy1, h_cy1, hr1, hr2, hr3, hr4, hr5, hr6], by omega⟩
  obtain ⟨r_oo, h_oo, h_oo_v⟩ := hoff_op
  have hop_sz : ∃ r : Usize, compact.OPENING = ok r ∧ r.val = 832 := by
    unfold compact.OPENING
    obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_add_ok 480#usize 128#usize (by omega)
    obtain ⟨r2, hr2, hr2v⟩ := PlatformWord.usize_add_ok r1 32#usize (by omega)
    obtain ⟨r3, hr3, hr3v⟩ := PlatformWord.usize_add_ok r2 32#usize (by omega)
    obtain ⟨r4, hr4, hr4v⟩ := PlatformWord.usize_add_ok r3 128#usize (by omega)
    obtain ⟨r5, hr5, hr5v⟩ := PlatformWord.usize_add_ok r4 32#usize (by omega)
    exact ⟨r5, by simp only [hr1, bind_ok, hr2, hr3, hr4, hr5], by omega⟩
  obtain ⟨r_op, h_op, h_op_v⟩ := hop_sz
  have hoff_nd : ∃ r : Usize, compact.OFF_NODES = ok r ∧ r.val = 28359 := by
    unfold compact.OFF_NODES compact.QUERIES
    obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_mul_ok 22#usize r_op (by rw [h22, h_op_v]; omega)
    rw [h22, h_op_v] at hr1v
    obtain ⟨r2, hr2, hr2v⟩ := PlatformWord.usize_add_ok r_oo r1 (by omega)
    exact ⟨r2, by simp only [h_op, bind_ok, hr1, h_oo, hr2], by omega⟩
  obtain ⟨r_on, h_on, h_on_v⟩ := hoff_nd
  have hmax_nd : ∃ r : Usize, compact.MAX_NODES = ok r ∧ r.val = 914 := by
    unfold compact.MAX_NODES
    obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_add_ok 146#usize 172#usize (by omega)
    obtain ⟨r2, hr2, hr2v⟩ := PlatformWord.usize_mul_ok 2#usize r1 (by rw [h2, hr1v, h146, h172]; omega)
    rw [h2, hr1v, h146, h172] at hr2v
    obtain ⟨r3, hr3, hr3v⟩ := PlatformWord.usize_add_ok 128#usize 150#usize (by omega)
    obtain ⟨r4, hr4, hr4v⟩ := PlatformWord.usize_add_ok r2 r3 (by omega)
    exact ⟨r4, by simp only [hr1, bind_ok, hr2, hr3, hr4], by omega⟩
  obtain ⟨r_mn, h_mn, h_mn_v⟩ := hmax_nd
  unfold compact.PROOF_BYTES compact.MAX_PROOF compact.FIXED
  obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_mul_ok 32#usize r_mn (by rw [h32, h_mn_v]; omega)
  rw [h32, h_mn_v] at hr1v
  obtain ⟨r2, hr2, hr2v⟩ := PlatformWord.usize_add_ok r_on r1 (by omega)
  exact ⟨r2, by simp only [h_mn, bind_ok, hr1, h_on, hr2], by omega⟩

/-- Exact byte decomposition of the emitted compact proof layout (`compact.rs`):
`10,055` B front + `18,304` B openings + `29,248` B (6 split node slots) = `57,607` B. -/
theorem compact_layout_decomposition :
    (8 + 8 + 7015 + 29 * 16 + 32 + 224 + 32 + 224 + 64 * 32) = 10055 ∧
    (22 * (480 + 128 + 32 + 32 + 128 + 32)) = 18304 ∧
    (32 * (146 + 146 + 128 + 172 + 172 + 150)) = 29248 ∧
    (10055 + 18304 + 29248) = 57607 := by
  decide

/-! ## 2. G32 `wAttemptFull` Stored `one_tx` Wire Length = 55,815 Bytes -/

/-- Every `HonestStoredRun.stored` wire published by G32 `wAttemptFull` has exact length `55,815`
bytes (`55,431` B pre-certificate + `384` B Stage-D certificate). -/
theorem wAttemptFull_stored_length_eq_55815
    (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide)
    (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact)
    (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2)
    (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) :
    (HonestStoredRun.stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs).length =
      55815 := by
  unfold HonestStoredRun.stored
  rw [List.length_append, HonestStoredRun.preCertificate_length, HonestCertificate.certificate_length]

/-- Exact byte decomposition of G32 `wAttemptFull`'s `one_tx` wire layout:
`10,055` B front + `18,304` B openings + `27,072` B (3 merged slots) + `384` B Stage-D cert = `55,815` B. -/
theorem wAttemptFull_layout_decomposition :
    (32 * (296 + 296 + 254)) = 27072 ∧
    (10055 + 18304 + 27072) = 55431 ∧
    (55431 + 384) = 55815 ∧
    (57607 - 55815) = 1792 := by
  decide

/-! ## 3. Non-Equality of Emitted Compact Proof and G32 `wAttemptFull` Stored Wire -/

/-- **Top Publication-Link Finding (Formalized)**: no 57,607-byte compact proof emitted by
`prover.prove_masked_attempt_timed_with_digest` (`attemptCode21` + `compactProofBytesOfPublication`)
can equal any 55,815-byte `HonestStoredRun.stored` wire published by G32 `wAttemptFull`.
Bridging them requires formalizing the downstream `one_tx::pack` pass (merging the 6 split node
slots into 3 merged slots and executing rows 33–39 to append the 384-byte Stage-D certificate). -/
theorem emitted_compact_length_ne_wAttemptFull_stored
    (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide)
    (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact)
    (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2)
    (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)
    (compactWire : Bytes) (hcompact : compactWire.length = 57607) :
    compactWire ≠ HonestStoredRun.stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs := by
  intro heq
  have h1 := congrArg List.length heq
  rw [hcompact, wAttemptFull_stored_length_eq_55815] at h1
  omega

/-- Every `compactProofBytesOfPublication` begins with the 8-byte `"R1P3CB18"` magic header. -/
theorem compactProofBytesOfPublication_magic (pub : Publication) :
    (compactProofBytesOfPublication pub).take 8 = compactMagicBytes := by
  unfold compactProofBytesOfPublication compactMagicBytes
  rfl

/-! ## 4. Agreement on Merkle Node Domain Separator (`pin3`) -/

/-- On `pin3`, the prover chain's `AspisRR.Fixed.nodeAddress` and G32's `AspisRR.RoundKS23.node`
are **identical** (66 bytes: `[0x12] ++ bytes left ++ [0xFF] ++ bytes right`). -/
theorem node_separator_agrees (left right : State) :
    AspisRR.Fixed.nodeAddress left right = AspisRR.RoundKS23.node ![left, right] := by
  simp [AspisRR.Fixed.nodeAddress, AspisRR.RoundKS23.node, AspisRR.RoundKS9.nodeC]

#print axioms compact_proof_bytes_eq_57607
#print axioms compact_layout_decomposition
#print axioms wAttemptFull_stored_length_eq_55815
#print axioms wAttemptFull_layout_decomposition
#print axioms emitted_compact_length_ne_wAttemptFull_stored
#print axioms compactProofBytesOfPublication_magic
#print axioms node_separator_agrees

end CpLink
end
