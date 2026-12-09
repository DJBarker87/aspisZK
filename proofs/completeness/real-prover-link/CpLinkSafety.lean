import PlatformWord
import R2LAsmStatement
import CpLinkPackEmitted

/-!
# Round B (C1) Safety & (C2) Liveness Reduction of `RealR1_client.publication.prove_for_publication` (`CpLinkSafety`)

Proves unconditionally (32-bit and 64-bit, zero `I1.PlatformWord64`, zero stdlib rows, zero `sorry`):

1. **`one_tx_proof_bytes_eq_55815`**:
   `ProverAspis.verifier.candidate.one_tx.format.PROOF_BYTES = ok r` with `r.val = 55815`
   (`28,359 + 32 * (296 + 296 + 254) + 384 = 55,815`).
2. **`finish_publication_ok_implies_self_verified`**:
   Whenever `RealR1_client.publication.finish_publication pub compiled result entered = ok (.Ok published)`,
   the emitted client prover has verified `1 ≤ result.attempts ≤ 8`, `result.attempts = entered`,
   packed `result.proof` via `verifier.candidate.one_tx.pack HostSha256` into `body`, **self-verified
   `body` via `verifier.candidate.one_tx.verify_unobserved HostSha256 pub (Vec.deref body) () = ok (.Ok ())`**,
   checked `body.val.length = 55815`, and framed `body` via `frame_for_publication`.
3. **`prove_for_publication_ok_implies_self_verified` (C1 SAFETY)**:
   Whenever `RealR1_client.publication.prove_for_publication` returns `ok ((.Ok published, ...), store')`,
   its packed body `body` (of exact length `55,815` bytes) satisfies the CLIENT emission's
   `ProverAspis.verifier.candidate.one_tx.verify_unobserved HostSha256 pub (Vec.deref body) () = ok (.Ok ())`
   (and under `HostSha256VerifyIdealQuick H pub (Vec.deref body)`, satisfies `verify_unobserved` under
   `Asm.oracleDigest H`).
4. **`prove_for_publication_ok_framed_body_slice`**:
   When `encode_pool_v1_pair_verified_afterstate_v1` returns `ok (.Ok pre)`, `published.proof.val`
   equals `pre.val ++ body.val` with length `688 + 55815 = 56503`, so `published.proof.val.drop 688 = body.val`,
   matching the on-chain adapter slice `[688..56503]` in `AspisPaymentResult.concrete_result`.
5. **`prove_for_publication_liveness_of_pack_verify` (C2 LIVENESS REDUCTION)**:
   Whenever the emitted core retrying prover returns `ok (.Ok retried, store', provider, ())` with
   `1 ≤ retried.attempts.val ≤ 8` and `retried.attempts = provider.entered`, AND `one_tx.pack`
   succeeds with a 55,815-byte `body`, AND `one_tx.verify_unobserved` accepts `body`, AND
   `frame_for_publication` succeeds, THEN `prove_for_publication` returns `ok ((.Ok published, ...), store')`.

## Exact Cross-Emission Link Status (C1 Gap Naming)

- **Client emission** (`ProverAspis`, `crates/aspis-r1-cost-probe` with `prover` feature):
  `RealR1_client.publication.prove_for_publication` self-verifies `body` via
  `ProverAspis.verifier.candidate.one_tx.verify_unobserved` using `prover.HostSha256`.
- **Soundness / on-chain emission** (`AspisX1`, `r1_pool_adapter` + `aspis_r1_cost_probe` SBF verifier):
  `AspisRefine.Payment.concrete_result` (`AspisPaymentResult.lean:12-30`), `AspisRefine.Stage2.entry`
  (`AspisStage2Entry.lean:123`), and `AspisRefine.Adapter.acceptance_join` (`AspisAcceptanceJoin.lean:59`)
  verify `proofData[688..56503]` via `AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved`
  using `SolanaDigest` (`sol_sha256` syscall, idealized to `dig H`).
- **Named Gap**: Although both extractions translate the same frozen Rust source
  (`crates/aspis-r1-cost-probe/src/one_tx.rs:969`, pin `141b8f6681f`), **no Lean theorem currently
  equates** `ProverAspis.verifier.candidate.one_tx.verify_unobserved` with
  `AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved` (nor equates
  `prover.HostSha256` with `SolanaDigest` / `dig H`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open PTOP.R2L PTOP.R2L.Asm
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

private theorem list_clone_u8_cp (l : List U8) :
    List.clone core.clone.CloneU8.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold List.clone at ih ⊢
    simp only [List.mapM_with_length, liftFun1, core.clone.impls.CloneU8.clone,
      ih, bind_tc_eq, bind_ok]
    rfl

private theorem slice_to_vec_u8_cp (s : Slice U8) :
    ∃ v : alloc.vec.Vec U8,
      alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v ∧
      v.val = s.val := by
  unfold alloc.slice.Slice.to_vec Slice.clone
  rw [list_clone_u8_cp]
  simp only [bind_tc_eq, bind_ok]
  refine ⟨alloc.vec.Vec.from s.val s.property, rfl, alloc.vec.Vec.from_val s.val s.property⟩

private theorem vec_extend_from_slice_u8_cp (v : alloc.vec.Vec U8) (s : Slice U8)
    (hlen : v.length + s.length ≤ Usize.max) :
    ∃ out : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok out ∧
      out.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [hlen, ↓reduceDIte]
  have hclone : List.clone core.clone.CloneU8.clone s.val = ok ⟨s.val, rfl⟩ :=
    list_clone_u8_cp s.val
  have hlen' : (v.val ++ s.val).length ≤ Usize.max := by
    rw [List.length_append]
    exact hlen
  refine ⟨alloc.vec.Vec.from (v.val ++ s.val) hlen', ?_, alloc.vec.Vec.from_val _ hlen'⟩
  change (do let s' ← List.clone core.clone.CloneU8.clone s.val
             ok (alloc.vec.Vec.from (v.val ++ s'.val) _)) = _
  rw [hclone]
  simp only [bind_tc_eq, bind_ok]

/-- `RealR1_client.publication.frame_for_publication` prepends the 688-byte encoded
`candidate_afterstate` prefix to the packed proof `body` (32-bit unconditional). -/
theorem frame_for_publication_prefix_688
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (body : Slice U8) (pre : Array U8 688#usize)
    (henc : aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      afterstate = ok (.Ok pre))
    (hlen : pre.val.length + body.length ≤ Usize.max) :
    ∃ framed : alloc.vec.Vec U8,
      RealR1_client.publication.frame_for_publication afterstate body = ok (.Ok framed) ∧
      framed.val = pre.val ++ body.val := by
  obtain ⟨v, hv_eq, hv_val⟩ := slice_to_vec_u8_cp (Array.to_slice pre)
  have hvalPre : v.val = pre.val := by
    rw [hv_val]
    exact alloc.vec.Vec.from_val pre.val (Nat.le_trans (Nat.le_add_right _ _) hlen)
  have hlen' : v.length + body.length ≤ Usize.max := by
    change v.val.length + body.length ≤ Usize.max
    rw [hvalPre]
    exact hlen
  obtain ⟨out, hout, hval⟩ := vec_extend_from_slice_u8_cp v body hlen'
  have hv : out.val = pre.val ++ body.val := by
    rw [hval, hvalPre]
  refine ⟨out, ?_, hv⟩
  unfold RealR1_client.publication.frame_for_publication
  rw [henc]
  simp only [bind_ok, Aeneas.Std.lift, hv_eq, hout]

/-- Idealization of `HostSha256` to `Asm.oracleDigest H` inside `verifier.candidate.one_tx.verify_unobserved`. -/
def HostSha256VerifyIdealQuick (H : Bytes → State)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (body : Slice U8) : Prop :=
  verifier.candidate.one_tx.verify_unobserved
      prover.HostSha256.Insts.Aspis_coreDigestDigest32 pub body () =
    verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub body H

/-! ## 1. Unconditional 32-Bit Evaluation of `one_tx.format.PROOF_BYTES` = 55,815 -/

/-- Unconditional (32-bit and 64-bit) evaluation of `compact.OFF_NODES` = 28,359. -/
theorem compact_off_nodes_eq_28359 :
    ∃ r : Usize, compact.OFF_NODES = ok r ∧ r.val = 28359 := by
  have h1 : (1#usize).val = 1 := rfl
  have h10 : (10#usize).val = 10 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h22 : (22#usize).val = 22 := rfl
  have h28 : (28#usize).val = 28 := rfl
  have h29 : (29#usize).val = 29 := rfl
  have h32 : (32#usize).val = 32 := rfl
  have h64 : (64#usize).val = 64 := rfl
  have h87 : (87#usize).val = 87 := rfl
  have h128 : (128#usize).val = 128 := rfl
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
  unfold compact.OFF_NODES compact.QUERIES
  obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_mul_ok 22#usize r_op (by rw [h22, h_op_v]; omega)
  rw [h22, h_op_v] at hr1v
  obtain ⟨r2, hr2, hr2v⟩ := PlatformWord.usize_add_ok r_oo r1 (by omega)
  exact ⟨r2, by simp only [h_op, bind_ok, hr1, h_oo, hr2], by omega⟩

private theorem slot_nodes_index_0 :
    Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES 0#usize = ok 296#usize := by
  unfold verifier.candidate.one_tx.format.SLOT_NODES
  rfl

private theorem slot_nodes_index_1 :
    Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES 1#usize = ok 296#usize := by
  unfold verifier.candidate.one_tx.format.SLOT_NODES
  rfl

private theorem slot_nodes_index_2 :
    Array.index_usize verifier.candidate.one_tx.format.SLOT_NODES 2#usize = ok 254#usize := by
  unfold verifier.candidate.one_tx.format.SLOT_NODES
  rfl

/-- Unconditional (32-bit and 64-bit) evaluation of `verifier.candidate.one_tx.format.PROOF_BYTES` = 55,815. -/
theorem one_tx_proof_bytes_eq_55815 :
    ∃ r : Usize, verifier.candidate.one_tx.format.PROOF_BYTES = ok r ∧ r.val = 55815 := by
  obtain ⟨at0, hat0, hat0v⟩ := compact_off_nodes_eq_28359
  have h0lt : (0#usize < 3#usize) := by change (0 : Nat) < 3; omega
  have h1lt : (1#usize < 3#usize) := by change (1 : Nat) < 3; omega
  have h2lt : (2#usize < 3#usize) := by change (2 : Nat) < 3; omega
  have h3nlt : ¬ (3#usize < 3#usize) := by change ¬ ((3 : Nat) < 3); omega
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  have h32 : (32#usize).val = 32 := rfl
  have h296 : (296#usize).val = 296 := rfl
  have h254 : (254#usize).val = 254 := rfl
  have hm0 : (Usize.wrapping_mul 32#usize 296#usize).val = 9472 := by
    have := PlatformWord.usize_wrapping_mul_val 32#usize 296#usize (by rw [h32, h296]; omega)
    rw [h32, h296] at this; exact this
  have hm2 : (Usize.wrapping_mul 32#usize 254#usize).val = 8128 := by
    have := PlatformWord.usize_wrapping_mul_val 32#usize 254#usize (by rw [h32, h254]; omega)
    rw [h32, h254] at this; exact this
  let at1 := Usize.wrapping_add at0 (Usize.wrapping_mul 32#usize 296#usize)
  have hat1v : at1.val = 37831 := by
    have h := PlatformWord.usize_wrapping_add_val at0 (Usize.wrapping_mul 32#usize 296#usize) (by omega)
    change (Usize.wrapping_add at0 (Usize.wrapping_mul 32#usize 296#usize)).val = 37831
    omega
  let at2 := Usize.wrapping_add at1 (Usize.wrapping_mul 32#usize 296#usize)
  have hat2v : at2.val = 47303 := by
    have h := PlatformWord.usize_wrapping_add_val at1 (Usize.wrapping_mul 32#usize 296#usize) (by omega)
    change (Usize.wrapping_add at1 (Usize.wrapping_mul 32#usize 296#usize)).val = 47303
    omega
  let at3 := Usize.wrapping_add at2 (Usize.wrapping_mul 32#usize 254#usize)
  have hat3v : at3.val = 55431 := by
    have h := PlatformWord.usize_wrapping_add_val at2 (Usize.wrapping_mul 32#usize 254#usize) (by omega)
    change (Usize.wrapping_add at2 (Usize.wrapping_mul 32#usize 254#usize)).val = 55431
    omega
  have hi1 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    have := PlatformWord.usize_wrapping_add_one 0#usize (by rw [h0v]; omega)
    rw [h0v] at this; rw [h1v]; exact this
  have hi2 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq
    have := PlatformWord.usize_wrapping_add_one 1#usize (by rw [h1v]; omega)
    rw [h1v] at this; rw [h2v]; exact this
  have hi3 : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
    apply UScalar.eq_of_val_eq
    have := PlatformWord.usize_wrapping_add_one 2#usize (by rw [h2v]; omega)
    rw [h2v] at this; rw [h3v]; exact this
  have hoff_cert : verifier.candidate.one_tx.format.OFF_CERTIFICATE = ok at3 := by
    unfold verifier.candidate.one_tx.format.OFF_CERTIFICATE
      verifier.candidate.one_tx.format.slot_offset
      verifier.candidate.one_tx.format.OFF_NODES
    rw [hat0]; simp only [bind_ok]
    unfold verifier.candidate.one_tx.format.slot_offset_loop
    rw [loop_step_2]
    have hb0 : verifier.candidate.one_tx.format.slot_offset_loop.body 3#usize at0 0#usize =
        ok (ControlFlow.cont (at1, 1#usize)) := by
      unfold verifier.candidate.one_tx.format.slot_offset_loop.body
      rw [if_pos h0lt, slot_nodes_index_0]
      simp only [Aeneas.Std.lift, bind_ok, hi1]; rfl
    rw [hb0, bind_ok]; dsimp only
    rw [loop_step_2]
    have hb1 : verifier.candidate.one_tx.format.slot_offset_loop.body 3#usize at1 1#usize =
        ok (ControlFlow.cont (at2, 2#usize)) := by
      unfold verifier.candidate.one_tx.format.slot_offset_loop.body
      rw [if_pos h1lt, slot_nodes_index_1]
      simp only [Aeneas.Std.lift, bind_ok, hi2]; rfl
    rw [hb1, bind_ok]; dsimp only
    rw [loop_step_2]
    have hb2 : verifier.candidate.one_tx.format.slot_offset_loop.body 3#usize at2 2#usize =
        ok (ControlFlow.cont (at3, 3#usize)) := by
      unfold verifier.candidate.one_tx.format.slot_offset_loop.body
      rw [if_pos h2lt, slot_nodes_index_2]
      simp only [Aeneas.Std.lift, bind_ok, hi3]; rfl
    rw [hb2, bind_ok]; dsimp only
    rw [loop_step_2]
    have hb3 : verifier.candidate.one_tx.format.slot_offset_loop.body 3#usize at3 3#usize =
        ok (ControlFlow.done at3) := by
      unfold verifier.candidate.one_tx.format.slot_offset_loop.body
      rw [if_neg h3nlt]
    rw [hb3, bind_ok]
  have hcert : ∃ c : Usize, verifier.candidate.one_tx.CERTIFICATE_BYTES = ok c ∧ c.val = 384 := by
    unfold verifier.candidate.one_tx.CERTIFICATE_BYTES
    have h6 : (6#usize).val = 6 := rfl
    have h2 : (2#usize).val = 2 := rfl
    obtain ⟨r1, hr1, hr1v⟩ := PlatformWord.usize_mul_ok 6#usize 2#usize (by rw [h6, h2]; omega)
    rw [h6, h2] at hr1v
    obtain ⟨r2, hr2, hr2v⟩ := PlatformWord.usize_mul_ok r1 32#usize (by rw [h32, hr1v]; omega)
    rw [h32, hr1v] at hr2v
    exact ⟨r2, by simp only [hr1, bind_ok, hr2], by omega⟩
  obtain ⟨c, hc, hcv⟩ := hcert
  unfold verifier.candidate.one_tx.format.PROOF_BYTES
  obtain ⟨r, hr, hrv⟩ := PlatformWord.usize_add_ok at3 c (by omega)
  exact ⟨r, by simp only [hoff_cert, bind_ok, hc, hr], by omega⟩

/-! ## 2. (C1) SAFETY of `finish_publication` and `prove_for_publication` (Unconditional) -/

/-- Whenever `RealR1_client.publication.finish_publication` returns `ok (.Ok published)`,
it has unconditionally verified `1 ≤ result.attempts.val ≤ 8`, `result.attempts = entered`,
packed `result.proof` into a `55,815`-byte `body`, **self-verified `body` via
`verifier.candidate.one_tx.verify_unobserved HostSha256`**, and framed `body` via
`frame_for_publication`. Zero platform assumptions, zero stdlib rows. -/
theorem finish_publication_ok_implies_self_verified
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (result : prover.RetriedProof) (entered : Usize)
    (published : RealR1_client.publication.Publication)
    (hok : RealR1_client.publication.finish_publication pub compiled result entered = ok (.Ok published)) :
    ∃ (body : alloc.vec.Vec U8) (proofBytes : Usize),
      1 ≤ result.attempts.val ∧
      result.attempts.val ≤ 8 ∧
      result.attempts = entered ∧
      verifier.candidate.one_tx.pack prover.HostSha256.Insts.Aspis_coreDigestDigest32
        pub (alloc.vec.Vec.deref result.proof) () = ok (.Ok body) ∧
      verifier.candidate.one_tx.verify_unobserved prover.HostSha256.Insts.Aspis_coreDigestDigest32
        pub (alloc.vec.Vec.deref body) () = ok (.Ok ()) ∧
      verifier.candidate.one_tx.format.PROOF_BYTES = ok proofBytes ∧
      proofBytes.val = 55815 ∧
      body.val.length = 55815 ∧
      RealR1_client.publication.frame_for_publication
        compiled.public_statement.candidate_afterstate (alloc.vec.Vec.deref body) =
        ok (.Ok published.proof) ∧
      published.attempts = result.attempts ∧
      published.selected_account_index = Usize.wrapping_sub result.attempts 1#usize ∧
      published.audit = result.audit := by
  unfold RealR1_client.publication.finish_publication at hok
  by_cases h0 : result.attempts = 0#usize
  · rw [if_pos h0] at hok; cases Result.ok_injective hok
  · rw [if_neg h0] at hok
    by_cases h8 : result.attempts > 8#usize
    · rw [if_pos h8] at hok; cases Result.ok_injective hok
    · rw [if_neg h8] at hok
      by_cases he : (result.attempts != entered) = true
      · rw [if_pos he] at hok; cases Result.ok_injective hok
      · rw [if_neg he] at hok
        have hlo : 1 ≤ result.attempts.val := by
          have hne0 : result.attempts.val ≠ 0 := by
            intro hv; apply h0; apply UScalar.eq_of_val_eq; exact hv
          omega
        have hhi : result.attempts.val ≤ 8 := by
          have h8v : (8#usize).val = 8 := rfl
          have hnotgt : ¬ (result.attempts.val > (8#usize).val) := h8
          omega
        have hent : result.attempts = entered :=
          UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using he)
        simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hok
        obtain ⟨r, hr, h1⟩ := res_bind_eq_ok hok
        cases r with
        | Err e => cases Result.ok_injective h1
        | Ok body =>
          obtain ⟨r1, hr1, h2⟩ := res_bind_eq_ok h1
          cases r1 with
          | Err e => cases Result.ok_injective h2
          | Ok u =>
            cases u
            obtain ⟨i1, hi1, h3⟩ := res_bind_eq_ok h2
            by_cases hlenNe : (alloc.vec.Vec.len body != i1) = true
            · rw [if_pos hlenNe] at h3; cases Result.ok_injective h3
            · rw [if_neg hlenNe] at h3
              have hlen_eq : alloc.vec.Vec.len body = i1 :=
                UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hlenNe)
              obtain ⟨r2, hr2, h4⟩ := res_bind_eq_ok h3
              cases r2 with
              | Err e => cases Result.ok_injective h4
              | Ok proof =>
                have hpub := core.result.Result.Ok.inj (Result.ok_injective h4)
                obtain ⟨pb, hpb, hpbv⟩ := one_tx_proof_bytes_eq_55815
                have hi1_eq : i1 = pb := Result.ok_injective (hi1.symm.trans hpb)
                have hbody_len : body.val.length = 55815 := by
                  have h1' : (alloc.vec.Vec.len body).val = pb.val := by rw [hlen_eq, hi1_eq]
                  simpa [alloc.vec.Vec.len, hpbv] using h1'
                refine ⟨body, i1, hlo, hhi, hent, hr, hr1, hi1, ?_, hbody_len, ?_, ?_, ?_, ?_⟩
                · rw [hi1_eq]; exact hpbv
                · rw [← hpub]; exact hr2
                · rw [← hpub]
                · rw [← hpub]
                · rw [← hpub]

/-- **(C1) SAFETY of `RealR1_client.publication.prove_for_publication` (Unconditional)**:
Whenever the emitted `prove_for_publication` returns `ok ((.Ok published, entropy', entered), store')`,
there exist a core retried proof `retried` and packed 55,815-byte body `body` such that:
1. `one_tx.pack HostSha256` produced `body` from `retried.proof`,
2. **the client emission's `verifier.candidate.one_tx.verify_unobserved HostSha256` accepted `body` (`ok (.Ok ())`)**,
3. `body.val.length = 55815` and `frame_for_publication` framed `body` into `published.proof`,
4. `1 ≤ published.attempts.val ≤ 8`, `published.attempts = entered`, and
   `published.selected_account_index.val = published.attempts.val - 1`.

Zero `PlatformWord64`, zero stdlib rows, zero `sorry`. -/
theorem prove_for_publication_ok_implies_self_verified
    {S E : Type}
    (stStore : StateOnlyMaskNonceStore S) (ent : EntropySource E)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store store' : S) (entropy entropy' : E)
    (keys : Array (Array U8 32#usize) 8#usize)
    (published : RealR1_client.publication.Publication) (entered : Usize)
    (hok : RealR1_client.publication.prove_for_publication stStore ent pub compiled store entropy keys =
      ok ((.Ok published, entropy', entered), store')) :
    ∃ (retried : prover.RetriedProof)
      (provider : RealR1_client.publication.PublicationSecrets E)
      (body : alloc.vec.Vec U8),
      prover.prove_masked_retrying_from_timed_with_digest
        prover.HostSha256.Insts.Aspis_coreDigestDigest32
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider ent)
        stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled transport.Variant.S2 () store { keys, entered := 0#usize, entropy } () =
        ok (.Ok retried, store', provider, ()) ∧
      verifier.candidate.one_tx.pack prover.HostSha256.Insts.Aspis_coreDigestDigest32
        pub (alloc.vec.Vec.deref retried.proof) () = ok (.Ok body) ∧
      verifier.candidate.one_tx.verify_unobserved prover.HostSha256.Insts.Aspis_coreDigestDigest32
        pub (alloc.vec.Vec.deref body) () = ok (.Ok ()) ∧
      body.val.length = 55815 ∧
      RealR1_client.publication.frame_for_publication
        compiled.public_statement.candidate_afterstate (alloc.vec.Vec.deref body) =
        ok (.Ok published.proof) ∧
      1 ≤ published.attempts.val ∧
      published.attempts.val ≤ 8 ∧
      published.attempts = entered ∧
      published.selected_account_index.val = published.attempts.val - 1 := by
  unfold RealR1_client.publication.prove_for_publication at hok
  obtain ⟨⟨result, store1, provider, u⟩, hcore, hcont⟩ := res_bind_eq_ok hok
  cases u
  cases result with
  | Err error =>
      have ht := Result.ok_injective hcont
      have hf := congrArg (fun x => x.1.1) ht
      cases hf
  | Ok retried =>
      obtain ⟨pubRes, hfin, hret⟩ := res_bind_eq_ok hcont
      have ht := Result.ok_injective hret
      have hpubRes : pubRes = .Ok published := congrArg (fun x => x.1.1) ht
      have hent' : provider.entered = entered := congrArg (fun x => x.1.2.2) ht
      have hst' : store1 = store' := congrArg Prod.snd ht
      subst hpubRes; subst hst'; subst hent'
      obtain ⟨body, _, hlo, hhi, hent, hpack, hver, _, _, hblen, hframe, hatt, hidx, _⟩ :=
        finish_publication_ok_implies_self_verified pub compiled retried provider.entered published hfin
      refine ⟨retried, provider, body, hcore, hpack, hver, hblen, hframe, ?_, ?_, ?_, ?_⟩
      · rw [hatt]; exact hlo
      · rw [hatt]; exact hhi
      · rw [hatt]; exact hent
      · rw [hidx, hatt]
        have h1v : (1#usize).val = 1 := rfl
        have := PlatformWord.usize_wrapping_sub_val retried.attempts 1#usize (by omega)
        simpa [h1v] using this

/-- Under `HostSha256VerifyIdealQuick H pub` and `encode_pool_v1_pair_verified_afterstate_v1 = ok (.Ok pre)`,
the framed wire `published.proof` returned by `prove_for_publication` has exact length `56,503` bytes
(`688`-byte afterstate prefix + `55,815`-byte `body`), its slice `published.proof.val.drop 688` equals
`body.val` (matching `AspisPaymentResult.concrete_result`'s `[688..56503]` slice), and `body` passes
`verifier.candidate.one_tx.verify_unobserved` under both `HostSha256` and `Asm.oracleDigest H`. -/
theorem prove_for_publication_ok_framed_body_slice
    {S E : Type}
    (stStore : StateOnlyMaskNonceStore S) (ent : EntropySource E)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store store' : S) (entropy entropy' : E)
    (keys : Array (Array U8 32#usize) 8#usize)
    (published : RealR1_client.publication.Publication) (entered : Usize)
    (pre : Array U8 688#usize)
    (henc : aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      compiled.public_statement.candidate_afterstate = ok (.Ok pre))
    (H : Bytes → State)
    (hverIdeal : ∀ body : Slice U8, HostSha256VerifyIdealQuick H pub body)
    (hok : RealR1_client.publication.prove_for_publication stStore ent pub compiled store entropy keys =
      ok ((.Ok published, entropy', entered), store')) :
    ∃ body : alloc.vec.Vec U8,
      published.proof.val = pre.val ++ body.val ∧
      published.proof.val.length = 56503 ∧
      published.proof.val.drop 688 = body.val ∧
      body.val.length = 55815 ∧
      verifier.candidate.one_tx.verify_unobserved prover.HostSha256.Insts.Aspis_coreDigestDigest32
        pub (alloc.vec.Vec.deref body) () = ok (.Ok ()) ∧
      verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest
        pub (alloc.vec.Vec.deref body) H = ok (.Ok ()) := by
  obtain ⟨_, _, body, _, _, hver, hblen, hframe, _, _, _, _⟩ :=
    prove_for_publication_ok_implies_self_verified stStore ent pub compiled store store'
      entropy entropy' keys published entered hok
  have hderef : (alloc.vec.Vec.deref body).val = body.val := by
    simp [alloc.vec.Vec.deref]
  have hlen_bound : pre.val.length + (alloc.vec.Vec.deref body).length ≤ Usize.max := by
    have hp : pre.val.length = 688 := pre.property
    have hb : (alloc.vec.Vec.deref body).length = 55815 := by
      change (alloc.vec.Vec.deref body).val.length = 55815; rw [hderef]; exact hblen
    exact PlatformWord.le_usize_max_of_lt_2_32 (by omega)
  obtain ⟨framed, hfr2, hfr_val⟩ :=
    frame_for_publication_prefix_688 compiled.public_statement.candidate_afterstate
      (alloc.vec.Vec.deref body) pre henc hlen_bound
  have hfeq : framed = published.proof :=
    core.result.Result.Ok.inj (Result.ok_injective (hfr2.symm.trans hframe))
  subst hfeq
  rw [hderef] at hfr_val
  have hp : pre.val.length = 688 := pre.property
  refine ⟨body, hfr_val, ?_, ?_, hblen, hver, ?_⟩
  · rw [hfr_val, List.length_append, hp, hblen]
  · rw [hfr_val, List.drop_append_of_le_length (by omega)]
    rw [List.drop_eq_nil_of_le (by omega : pre.val.length ≤ 688)]
    rfl
  · rw [← hverIdeal (alloc.vec.Vec.deref body)]
    exact hver

/-! ## 3. (C2) LIVENESS REDUCTION of `prove_for_publication` (Unconditional) -/

/-- **(C2) LIVENESS REDUCTION of `prove_for_publication`**:
Whenever the emitted core retrying prover returns `ok (.Ok retried, store', provider, ())` with
`1 ≤ retried.attempts.val ≤ 8` and `retried.attempts = provider.entered`, AND downstream
`one_tx.pack`, `one_tx.verify_unobserved`, and `frame_for_publication` succeed (with
`body.val.length = 55815`), `RealR1_client.publication.prove_for_publication` returns
`ok ((.Ok published, provider.entropy, provider.entered), store')`.
Thus `prove_for_publication` can fail ONLY IF all 8 attempts refuse, an operational/terminal
error occurs, OR one of `one_tx.pack` / `one_tx.verify_unobserved` / `frame_for_publication` fails. -/
theorem prove_for_publication_liveness_of_pack_verify
    {S E : Type}
    (stStore : StateOnlyMaskNonceStore S) (ent : EntropySource E)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store store' : S) (entropy : E)
    (keys : Array (Array U8 32#usize) 8#usize)
    (retried : prover.RetriedProof)
    (provider : RealR1_client.publication.PublicationSecrets E)
    (body framed : alloc.vec.Vec U8)
    (hcore : prover.prove_masked_retrying_from_timed_with_digest
      prover.HostSha256.Insts.Aspis_coreDigestDigest32
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider ent)
      stStore
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled transport.Variant.S2 () store { keys, entered := 0#usize, entropy } () =
      ok (.Ok retried, store', provider, ()))
    (hlo : 1 ≤ retried.attempts.val) (hhi : retried.attempts.val ≤ 8)
    (hent : retried.attempts = provider.entered)
    (hpack : verifier.candidate.one_tx.pack prover.HostSha256.Insts.Aspis_coreDigestDigest32
      pub (alloc.vec.Vec.deref retried.proof) () = ok (.Ok body))
    (hver : verifier.candidate.one_tx.verify_unobserved prover.HostSha256.Insts.Aspis_coreDigestDigest32
      pub (alloc.vec.Vec.deref body) () = ok (.Ok ()))
    (hblen : body.val.length = 55815)
    (hframe : RealR1_client.publication.frame_for_publication
      compiled.public_statement.candidate_afterstate (alloc.vec.Vec.deref body) =
      ok (.Ok framed)) :
    RealR1_client.publication.prove_for_publication stStore ent pub compiled store entropy keys =
      ok ((.Ok {
        proof := framed,
        selected_account_index := Usize.wrapping_sub retried.attempts 1#usize,
        attempts := retried.attempts,
        audit := retried.audit
      }, provider.entropy, provider.entered), store') := by
  unfold RealR1_client.publication.prove_for_publication
  rw [hcore]
  simp only [bind_tc_eq, bind_ok]
  change (Aeneas.Std.bind
    (RealR1_client.publication.finish_publication pub compiled retried provider.entered)
    (fun publication => ok ((publication, provider.entropy, provider.entered), store'))) = _
  unfold RealR1_client.publication.finish_publication
  have hne0 : retried.attempts ≠ 0#usize := by
    intro h; have := congrArg UScalar.val h; change retried.attempts.val = 0 at this; omega
  have hnotgt8 : ¬ (retried.attempts > 8#usize) := by
    change ¬ (retried.attempts.val > 8); omega
  have hne_ent : (retried.attempts != provider.entered) = false := by simp [hent]
  simp only [hne0, hnotgt8, hne_ent, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok]
  rw [hpack]; simp only [bind_ok]
  rw [hver]; simp only [bind_ok]
  obtain ⟨pb, hpb, hpbv⟩ := one_tx_proof_bytes_eq_55815
  rw [hpb]; simp only [bind_ok]
  have hlen_eq : alloc.vec.Vec.len body = pb := by
    apply UScalar.eq_of_val_eq
    change body.val.length = pb.val
    omega
  have hlen_ne : (alloc.vec.Vec.len body != pb) = false := by simp [hlen_eq]
  simp only [hlen_ne, Bool.false_eq_true, ↓reduceIte, hframe, bind_ok]

#print axioms compact_off_nodes_eq_28359
#print axioms one_tx_proof_bytes_eq_55815
#print axioms finish_publication_ok_implies_self_verified
#print axioms prove_for_publication_ok_implies_self_verified
#print axioms prove_for_publication_ok_framed_body_slice
#print axioms prove_for_publication_liveness_of_pack_verify

end CpLink
end
