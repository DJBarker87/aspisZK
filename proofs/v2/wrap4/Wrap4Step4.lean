import AspisV2Wrap4.Funs
import AspisV2.Funs
import AspisV2Prover.Funs
import AspisV2Client.Funs
import Calculations
import Nonce
import Layout14

/-!
# Wrap4Step4 — Discharged Wrapper Axioms, Key-Derivation Totality, and Full Browser Entry-Path Specs

Targets the `V2-PIN-5R7` client-only emission `AspisV2Wrap4` (zero new axioms in
`TypesExternal.lean` and `FunsExternal.lean`, wired directly to pinned `V2-PIN-5`
`AspisV2` `323ccaad` and `AspisV2Prover` `6dd16b61`) alongside `AspisV2Client` (`dd53cea7`).

Covers:
1. All seven Poseidon2-24 functions (proved equal to `AspisV2Client` and pinned Pool/sponge specs).
2. `derive_identity_key_24_with_digest`:
   - `derive_identity_key_24_with_digest_canonical` (partial correctness),
   - `derive_identity_key_24_with_digest_loop0_total` (total termination + canonicality using only standard axioms),
   - `derive_identity_key_24_with_digest_total` (full termination + canonicality under zeroize totality),
   - `derive_identity_key_24_with_digest_not_total_all_ff` (exact necessity counterexample: all-`0xff` oracle diverges),
   - `derive_identity_key_ro_fail_lt_2_neg_203` (2-block RO termination failure `< 2^-203`).
3. Extended browser entry-path specs:
   - `HostDigest24` (ZST `Digest32` adapter forwarding directly to pinned `AspisV2Prover.aspis_prover.host_hashv`),
   - `envelope_v2` (`delivery_digest_24_with_digest`, `encode_carrier_24_with_digest`),
   - `rpc_bridge` (`Bridge24::new`, `validate_owned_account_24`, `validate_multiple_accounts_len_24`,
     `reserve_nonce_accepted_24`, `fixed_8_lane_order_24`),
   - `local_payment_v2` (`check_bytes32_eq`, `check_carrier_digest_24`, `check_digest24_eq`,
     `withdrawal_amount_valid_24`, `destination_valid_24`, `bump_hints_plan_24`, `select_bump_hints_24`,
     `prepare_finalize_withdrawal_24_with_digest`, `prepare_finalize_transfer_24_with_digest`),
   - `browser_payment_v2` (`select_sweep_mode_24`, `sweep_with_host_24`, `BrowserProverAdapter24`,
     `prove_payment_for_publication_24_with_digest`, `browser_payment_new_24_with_digest`,
     `browser_payment_new_24_with_mode`, `browser_payment_new_24_host_with_mode`).

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section
namespace V2.Wrap4

open Aeneas Aeneas.Std Result ControlFlow
open V2.ClientProof
open V2.Funds.BoundedCollision
open Perm (StateCanonical State24 state24OfArray digest24OfArray DigestCanonical digestOfState24)

/-! ## Helper lemmas for `Aeneas.Std.Result` (`ITree`) -/

theorem result_bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : Std.bind x f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa only [bind_ok] using h⟩
  | vis e k =>
    have h' : Result.vis e (fun y => Std.bind (k y) f) = .ok b := by
      simpa only [bind_vis] using h
    have hm := congrArg Result.match h'
    simp only [Result.match.vis, Result.match.ok] at hm
    cases hm
  | div =>
    have h' : (Result.div : Result β) = .ok b := by
      simpa only [bind_div] using h
    have hm := congrArg Result.match h'
    simp only [Result.match.div, Result.match.ok] at hm
    cases hm

theorem lift_bind_eq_ok {α β : Type} {a : α} {f : α → Result β} {b : β}
    (h : Std.bind (lift a) f = .ok b) : f a = .ok b := by
  simpa only [lift, bind_ok] using h

/-- Partial-correctness invariant for `Aeneas.Std.loop` (`partial_fixpoint`). -/
theorem loop_invariant {S R : Type} (body : S → Result (ControlFlow S R))
    (P : S → Prop) (Q : R → Prop)
    (hcont : ∀ s s', P s → body s = .ok (.cont s') → P s')
    (hdone : ∀ s r, P s → body s = .ok (.done r) → Q r) :
    ∀ s r, P s → loop body s = .ok r → Q r := by
  apply loop.fixpoint_induct (body := body) (motive := fun f => ∀ s r, P s → f s = .ok r → Q r)
  · apply Lean.Order.admissible_pi_apply (P := fun (s : S) (x : Result R) => ∀ r, P s → x = Result.ok r → Q r)
    intro s c hc hAll r hPs hsup
    unfold Result at c hc hAll hsup
    have hmem : c (Aeneas.Data.Coinductive.ITree.ret r) :=
      Aeneas.Data.Coinductive.ITree.csup_ret_mem (E := Aeneas.Std.RustEffect) (R := R) hc hsup
    exact hAll (Aeneas.Data.Coinductive.ITree.ret r) hmem r hPs rfl
  · intro f ih s r hPs hstep
    dsimp only at hstep
    obtain ⟨cf, hbody, hrest⟩ := result_bind_eq_ok hstep
    cases cf with
    | cont s' => exact ih s' r (hcont s s' hPs hbody) hrest
    | done r' =>
      have hr : r' = r := Result.ok_injective hrest
      subst hr
      exact hdone s r' hPs hbody

/-! ## 1. Discharging all seven Poseidon2-24 external axioms -/

theorem wrap4_permute24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.permute24 =
      AspisV2Client.aspis_statement.poseidon24.permute24 := by
  with_unfolding_all rfl

theorem wrap4_pair_leaf_compress_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.pair_leaf_compress_24 =
      AspisV2Client.aspis_statement.poseidon24.pair_leaf_compress_24 := by
  with_unfolding_all rfl

theorem wrap4_merkle_node_compress_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.merkle_node_compress_24 =
      AspisV2Client.aspis_statement.poseidon24.merkle_node_compress_24 := by
  with_unfolding_all rfl

theorem wrap4_hash_fields_state_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.hash_fields_state_24 =
      AspisV2Client.aspis_statement.poseidon24.hash_fields_state_24 := by
  with_unfolding_all rfl

theorem wrap4_hash_fields_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.hash_fields_24 =
      AspisV2Client.aspis_statement.poseidon24.hash_fields_24 := by
  with_unfolding_all rfl

theorem wrap4_derive_owner_key_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.derive_owner_key_24 =
      AspisV2Client.aspis_statement.poseidon24.derive_owner_key_24 := by
  with_unfolding_all rfl

theorem wrap4_derive_nullifier_state_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.derive_nullifier_state_24 =
      AspisV2Client.aspis_statement.poseidon24.derive_nullifier_state_24 := by
  with_unfolding_all rfl

theorem wrap4_derive_nullifier_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.derive_nullifier_24 =
      AspisV2Client.aspis_statement.poseidon24.derive_nullifier_24 := by
  with_unfolding_all rfl

theorem wrap4_derive_output_salts_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.derive_output_salts_24 =
      AspisV2Client.aspis_statement.poseidon24.derive_output_salts_24 := by
  with_unfolding_all rfl

theorem wrap4_is_valid_deposit_position_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.is_valid_deposit_position_24 =
      AspisV2Client.aspis_statement.poseidon24.is_valid_deposit_position_24 := by
  with_unfolding_all rfl

theorem wrap4_derive_deposit_salt_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.derive_deposit_salt_24 =
      AspisV2Client.aspis_statement.poseidon24.derive_deposit_salt_24 := by
  with_unfolding_all rfl

theorem wrap4_note_commitment_24_eq_client :
    AspisV2Wrap4.aspis_statement.poseidon24.note_commitment_24 =
      AspisV2Client.aspis_statement.poseidon24.note_commitment_24 := by
  with_unfolding_all rfl

theorem wrap4_pair_leaf_compress_24_spec (a b : Array U32 10#usize) (occ : Bool) :
    AspisV2Wrap4.aspis_statement.poseidon24.pair_leaf_compress_24 a b occ =
      AspisV2Pool.pair_forest_w24.pair_leaf_compress_24_pool a b occ := by
  rw [wrap4_pair_leaf_compress_24_eq_client]
  exact V2.ClientProof.pair a b occ

theorem wrap4_derive_owner_key_24_spec (k : Array U32 10#usize) (hk : Clean k.val) :
    ∃ v, AspisV2Wrap4.aspis_statement.poseidon24.derive_owner_key_24 k = .ok v ∧
      DigestCanonical v ∧
      digest24OfArray v = digestOfState24 (sponge 0x41530001 k.val) := by
  rw [wrap4_derive_owner_key_24_eq_client]
  exact V2.ClientProof.owner k hk

theorem wrap4_derive_nullifier_24_spec (k s : Array U32 10#usize) (hk : Clean k.val) (hs : Clean s.val) :
    ∃ v, AspisV2Wrap4.aspis_statement.poseidon24.derive_nullifier_24 k s = .ok v ∧
      DigestCanonical v ∧
      digest24OfArray v = digestOfState24 (sponge 0x41530002 (k.val ++ s.val)) := by
  rw [wrap4_derive_nullifier_24_eq_client]
  obtain ⟨t, ht, ct, et⟩ := V2.ClientProof.nullifierState k s hk hs
  obtain ⟨v, hv, ev, cv⟩ := V2.ClientProof.firstTen_spec t
  refine ⟨v, ?_, cv ct, by rw [ev, et]; rfl⟩
  rw [AspisV2Client.aspis_statement.poseidon24.derive_nullifier_24, ht, bind_ok]
  exact hv

theorem wrap4_derive_output_salts_24_spec (k s : Array U32 10#usize) (hk : Clean k.val) (hs : Clean s.val) :
    ∃ c r, AspisV2Wrap4.aspis_statement.poseidon24.derive_output_salts_24 k s = .ok (c, r) ∧
      DigestCanonical c ∧ DigestCanonical r ∧
      digest24OfArray c = squeeze (nf k s) 0x41530007 ∧
      digest24OfArray r = squeeze (nf k s) 0x41530008 := by
  rw [wrap4_derive_output_salts_24_eq_client]
  simpa only [AspisV2Client.f5w24_prover.client_wallet.salts] using V2.ClientProof.d1 k s hk hs

theorem wrap4_is_valid_deposit_position_24_spec (lane_id : Std.U8) (leaf_index : Std.U64) :
    AspisV2Wrap4.aspis_statement.poseidon24.is_valid_deposit_position_24 lane_id leaf_index =
      .ok (decide (lane_id.val < 8 ∧ leaf_index.val < 1048576)) := by
  unfold AspisV2Wrap4.aspis_statement.poseidon24.is_valid_deposit_position_24
  have hcast : (UScalar.cast .Usize lane_id).val = lane_id.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have := lane_id.hBounds
    scalar_tac
  have hshl : (Std.U64.wrapping_shl 1#u64 20#u32).val = 1048576 := by decide
  simp only [lift, bind_ok]
  by_cases hlane : UScalar.cast .Usize lane_id < 8#usize
  · have hl : lane_id.val < 8 := by
      change (UScalar.cast .Usize lane_id).val < (8#usize).val at hlane
      rw [hcast] at hlane
      exact hlane
    simp only [hlane, ite_true]
    congr 1
    by_cases hidx : leaf_index < Std.U64.wrapping_shl 1#u64 20#u32
    · have hi : leaf_index.val < 1048576 := by
        change leaf_index.val < (Std.U64.wrapping_shl 1#u64 20#u32).val at hidx
        rw [hshl] at hidx
        exact hidx
      simp [hidx, hl, hi]
    · have hi : ¬ leaf_index.val < 1048576 := by
        change ¬ leaf_index.val < (Std.U64.wrapping_shl 1#u64 20#u32).val at hidx
        rw [hshl] at hidx
        exact hidx
      simp [hidx, hi]
  · have hl : ¬ lane_id.val < 8 := by
      change ¬ (UScalar.cast .Usize lane_id).val < (8#usize).val at hlane
      rw [hcast] at hlane
      exact hlane
    simp [hlane, hl]

theorem wrap4_derive_deposit_salt_24_spec (lane_id : Std.U8) (leaf_index : Std.U64)
    (hl : lane_id.val < 8) (hi : leaf_index.val < 1048576) :
    ∃ v, AspisV2Wrap4.aspis_statement.poseidon24.derive_deposit_salt_24 lane_id leaf_index = .ok v ∧
      DigestCanonical v ∧
      digest24OfArray v =
        digestOfState24 (sponge 0x41530006
          [core.convert.num.FromU32U8.from lane_id, UScalar.cast .U32 leaf_index]) := by
  have hvalid : AspisV2Wrap4.aspis_statement.poseidon24.is_valid_deposit_position_24 lane_id leaf_index = .ok true := by
    rw [wrap4_is_valid_deposit_position_24_spec]
    simp [hl, hi]
  let i : Std.U32 := core.convert.num.FromU32U8.from lane_id
  let i1 : Std.U32 := UScalar.cast .U32 leaf_index
  let s : Slice Std.U32 := Array.to_slice (Array.make 2#usize [i, i1])
  have hi_val : i.val = lane_id.val := by
    change (UScalar.cast .U32 lane_id).val = lane_id.val
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    scalar_tac
  have hi1_val : i1.val = leaf_index.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    scalar_tac
  have hs_val : s.val = [i, i1] := by
    simp [s, Array.to_slice, Array.make]
  have hclean : Clean s.val := by
    rw [hs_val]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · unfold P24; omega
    · unfold P24; omega
  have hdom : AspisV2Client.aspis_statement.poseidon24.DOMAIN_DEPOSIT_SALT.val < P24 := by
    unfold AspisV2Client.aspis_statement.poseidon24.DOMAIN_DEPOSIT_SALT P24
    decide
  have hdom_eq : AspisV2Wrap4.aspis_statement.poseidon24.DOMAIN_DEPOSIT_SALT =
      AspisV2Client.aspis_statement.poseidon24.DOMAIN_DEPOSIT_SALT := by
    with_unfolding_all rfl
  obtain ⟨v, hv, cv, ev⟩ := V2.ClientProof.hashDigest s
    AspisV2Client.aspis_statement.poseidon24.DOMAIN_DEPOSIT_SALT hdom hclean
    (by rw [hs_val]; simp) (by rw [hs_val]; simp)
  refine ⟨v, ?_, cv, ?_⟩
  · unfold AspisV2Wrap4.aspis_statement.poseidon24.derive_deposit_salt_24
    rw [hvalid, bind_ok]
    simp only [massert, ite_true, bind_ok, lift]
    rw [wrap4_hash_fields_24_eq_client, hdom_eq]
    exact hv
  · rw [ev, hs_val]
    unfold AspisV2Client.aspis_statement.poseidon24.DOMAIN_DEPOSIT_SALT
    rfl

theorem wrap4_note_commitment_24_spec (k s : Array U32 10#usize) (v a : Std.U32)
    (hk : Clean k.val) (hs : Clean s.val) (hv : v.val < P24) (ha : a.val < P24) :
    ∃ out, AspisV2Wrap4.aspis_statement.poseidon24.note_commitment_24 k v a s = .ok out ∧
      DigestCanonical out ∧
      digest24OfArray out = digestOfState24 (sponge 0x41530003 (k.val ++ s.val ++ [v, a])) := by
  rw [wrap4_note_commitment_24_eq_client]
  exact V2.ClientProof.commitment k s v a hk hs hv ha

/-! ## 2. `derive_identity_key_24_with_digest`: Partial Correctness, Total Termination, Necessity, and RO Bound -/

theorem identity_block_24_spec {D : Type _} (inst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (account_seed : Array Std.U8 32#usize) (ctr : Std.U32) (digest : D) :
    AspisV2Wrap4.note_format_v2.identity_block_24 inst account_seed ctr digest =
      inst.digest digest
        (Array.to_slice
          (Array.make 3#usize
            [ AspisV2Wrap4.note_format_v2.IDENTITY_KEY_24_DOMAIN,
              Array.to_slice (Array.make 4#usize
                [ UScalar.cast .U8 ctr,
                  UScalar.cast .U8 (Std.U32.wrapping_shr ctr 8#u32),
                  UScalar.cast .U8 (Std.U32.wrapping_shr ctr 16#u32),
                  UScalar.cast .U8 (Std.U32.wrapping_shr ctr 24#u32) ]),
              Array.to_slice account_seed ])) := by
  unfold AspisV2Wrap4.note_format_v2.identity_block_24
  simp only [lift, bind_ok]

/-- Extract the 31-bit masked little-endian word at word offset `w < 8` of a 32-byte block. -/
def maskedWordAt (block : Array Std.U8 32#usize) (w : Nat) : Std.U32 :=
  let b0 : Std.U32 := UScalar.cast .U32 (block.val[4 * w]!)
  let b1 : Std.U32 := UScalar.cast .U32 (block.val[4 * w + 1]!)
  let b2 : Std.U32 := UScalar.cast .U32 (block.val[4 * w + 2]!)
  let b3 : Std.U32 := UScalar.cast .U32 (block.val[4 * w + 3]!)
  (((b0 ||| Std.U32.wrapping_shl b1 8#u32) |||
     Std.U32.wrapping_shl b2 16#u32) |||
    Std.U32.wrapping_shl b3 24#u32) &&& 2147483647#u32

/-- Deterministic word stream produced by a total `Digest32` block map `blk : Std.U32 → Array U8 32#usize`:
    position `n` reads word `n % 8` of counter block `UScalar.ofNatCore ((n / 8) % 2^32)`. -/
def ctrOfPos (n : Nat) : Std.U32 :=
  UScalar.ofNatCore ((n / 8) % 2^32) (Nat.mod_lt _ (by decide))

def streamWord (blk : Std.U32 → Array Std.U8 32#usize) (n : Nat) : Std.U32 :=
  maskedWordAt (blk (ctrOfPos n)) (n % 8)

/-- Stream-state alignment invariant tying `(ctr, block, widx)` to absolute word cursor `pos : Nat`. -/
def StreamAligned (blk : Std.U32 → Array Std.U8 32#usize)
    (ctr : Std.U32) (block : Array Std.U8 32#usize) (widx : Std.Usize) (pos : Nat) : Prop :=
  (widx = 8#usize ∧ pos % 8 = 0 ∧ ctr = ctrOfPos pos) ∨
  (widx.val < 8 ∧ pos % 8 = widx.val ∧ ctr = (ctrOfPos pos).wrapping_add 1#u32 ∧ block = blk (ctrOfPos pos))

private theorem ctrOfPos_succ_mod (pos : Nat) (hmod : pos % 8 = 7) :
    ctrOfPos (pos + 1) = (ctrOfPos pos).wrapping_add 1#u32 := by
  apply UScalar.eq_of_val_eq
  rw [ctrOfPos, Std.U32.wrapping_add_val_eq, ctrOfPos, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]
  have hdiv : (pos + 1) / 8 = pos / 8 + 1 := by omega
  rw [hdiv, UScalar.size]
  change (pos / 8 + 1) % 2 ^ 32 = (pos / 8 % 2 ^ 32 + 1) % 2 ^ 32
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32)]

private theorem ctrOfPos_succ_same (pos : Nat) (hmod : pos % 8 < 7) :
    ctrOfPos (pos + 1) = ctrOfPos pos := by
  have hdiv : (pos + 1) / 8 = pos / 8 := by omega
  simp [ctrOfPos, hdiv]

/-- Exact one-step evaluation of the inner loop body under a total `Digest32` block map `blk`. -/
private theorem derive_identity_key_inner_step {D : Type}
    (inst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (account_seed : Array Std.U8 32#usize) (digest : D)
    (blk : Std.U32 → Array Std.U8 32#usize)
    (hblk : ∀ c, AspisV2Wrap4.note_format_v2.identity_block_24 inst account_seed c digest = .ok (blk c))
    (i : Std.Usize) (hi : i.val < 10)
    (out : Array Std.U32 10#usize) (ctr : Std.U32)
    (block : Array Std.U8 32#usize) (widx : Std.Usize) (pos : Nat)
    (halign : StreamAligned blk ctr block widx pos) :
    ∃ (ctr1 : Std.U32) (block1 : Array Std.U8 32#usize) (widx2 : Std.Usize),
      StreamAligned blk ctr1 block1 widx2 (pos + 1) ∧
      (if (streamWord blk pos).val < 2147483647 then
        ∃ a : Array Std.U32 10#usize,
          a.val = out.val.set i.val (streamWord blk pos) ∧
          AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
            inst account_seed digest i out ctr block widx false =
            .ok (.cont (a, ctr1, block1, widx2, true))
      else
        AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
          inst account_seed digest i out ctr block widx false =
          .ok (.cont (out, ctr1, block1, widx2, false))) := by
  have h10 : (10#usize).val = 10 := rfl
  have hilen : i.val < out.val.length := by rw [out.property, h10]; exact hi
  have hP : (AspisV2Wrap4.aspis_core.field.P).val = 2147483647 := by
    unfold AspisV2Wrap4.aspis_core.field.P; decide
  have hstep_common :
      ∀ (ctr1 : Std.U32) (block1 : Array Std.U8 32#usize) (widx1 : Std.Usize),
      widx1.val < 8 →
      widx1.val = pos % 8 →
      block1 = blk (ctrOfPos pos) →
      ctr1 = (ctrOfPos pos).wrapping_add 1#u32 →
      (if widx = 8#usize then do
        let block2 ← AspisV2Wrap4.note_format_v2.identity_block_24 inst account_seed ctr digest
        let ctr2 ← lift (core.num.U32.wrapping_add ctr 1#u32)
        ok (ctr2, block2, 0#usize)
      else ok (ctr, block, widx)) = .ok (ctr1, block1, widx1) →
      ∃ (widx2 : Std.Usize),
        StreamAligned blk ctr1 block1 widx2 (pos + 1) ∧
        (if (streamWord blk pos).val < 2147483647 then
          ∃ a : Array Std.U32 10#usize,
            a.val = out.val.set i.val (streamWord blk pos) ∧
            AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
              inst account_seed digest i out ctr block widx false =
              .ok (.cont (a, ctr1, block1, widx2, true))
        else
          AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
            inst account_seed digest i out ctr block widx false =
            .ok (.cont (out, ctr1, block1, widx2, false))) := by
    intro ctr1 block1 widx1 hwlt hwmod hb1 hctr1 hbranch
    have hmul : (Std.Usize.wrapping_mul 4#usize widx1).val = 4 * widx1.val := by
      rw [Std.Usize.wrapping_mul_val_eq]
      have hsz : 4 * widx1.val < UScalar.size .Usize := by
        rw [UScalar.size]; exact V2.ProverRefine4.usize_lt_pow_big _ (by omega)
      exact Nat.mod_eq_of_lt hsz
    have hadd1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize widx1) 1#usize).val = 4 * widx1.val + 1 := by
      rw [Std.Usize.wrapping_add_val_eq, hmul]
      have hsz : 4 * widx1.val + 1 < UScalar.size .Usize := by
        rw [UScalar.size]; exact V2.ProverRefine4.usize_lt_pow_big _ (by omega)
      exact Nat.mod_eq_of_lt hsz
    have hadd2 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize widx1) 2#usize).val = 4 * widx1.val + 2 := by
      rw [Std.Usize.wrapping_add_val_eq, hmul]
      have hsz : 4 * widx1.val + 2 < UScalar.size .Usize := by
        rw [UScalar.size]; exact V2.ProverRefine4.usize_lt_pow_big _ (by omega)
      exact Nat.mod_eq_of_lt hsz
    have hadd3 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize widx1) 3#usize).val = 4 * widx1.val + 3 := by
      rw [Std.Usize.wrapping_add_val_eq, hmul]
      have hsz : 4 * widx1.val + 3 < UScalar.size .Usize := by
        rw [UScalar.size]; exact V2.ProverRefine4.usize_lt_pow_big _ (by omega)
      exact Nat.mod_eq_of_lt hsz
    have hw2val : (Std.Usize.wrapping_add widx1 1#usize).val = widx1.val + 1 := by
      rw [Std.Usize.wrapping_add_val_eq]
      have hsz : widx1.val + 1 < UScalar.size .Usize := by
        rw [UScalar.size]; exact V2.ProverRefine4.usize_lt_pow_big _ (by omega)
      exact Nat.mod_eq_of_lt hsz
    have hblen : block1.val.length = 32 := block1.property
    have hr0 : Array.index_usize block1 (Std.Usize.wrapping_mul 4#usize widx1) =
        .ok (block1.val[4 * widx1.val]!) := by
      simp [Array.index_usize, hmul, List.getElem?_eq_getElem (by omega : 4 * widx1.val < block1.val.length),
        getElem!_pos block1.val (4 * widx1.val) (by omega)]
    have hr1 : Array.index_usize block1 (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize widx1) 1#usize) =
        .ok (block1.val[4 * widx1.val + 1]!) := by
      simp [Array.index_usize, hadd1, List.getElem?_eq_getElem (by omega : 4 * widx1.val + 1 < block1.val.length),
        getElem!_pos block1.val (4 * widx1.val + 1) (by omega)]
    have hr2 : Array.index_usize block1 (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize widx1) 2#usize) =
        .ok (block1.val[4 * widx1.val + 2]!) := by
      simp [Array.index_usize, hadd2, List.getElem?_eq_getElem (by omega : 4 * widx1.val + 2 < block1.val.length),
        getElem!_pos block1.val (4 * widx1.val + 2) (by omega)]
    have hr3 : Array.index_usize block1 (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize widx1) 3#usize) =
        .ok (block1.val[4 * widx1.val + 3]!) := by
      simp [Array.index_usize, hadd3, List.getElem?_eq_getElem (by omega : 4 * widx1.val + 3 < block1.val.length),
        getElem!_pos block1.val (4 * widx1.val + 3) (by omega)]
    have halign' : StreamAligned blk ctr1 block1 (Std.Usize.wrapping_add widx1 1#usize) (pos + 1) := by
      by_cases h7 : widx1.val = 7
      · left
        have hw8 : Std.Usize.wrapping_add widx1 1#usize = 8#usize :=
          UScalar.eq_of_val_eq (by rw [hw2val]; change widx1.val + 1 = 8; omega)
        refine ⟨hw8, by omega, ?_⟩
        rw [hctr1, ctrOfPos_succ_mod pos (by omega)]
      · right
        have hlt7 : pos % 8 < 7 := by omega
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [hctr1, ctrOfPos_succ_same pos hlt7]
        · rw [hb1, ctrOfPos_succ_same pos hlt7]
    refine ⟨Std.Usize.wrapping_add widx1 1#usize, halign', ?_⟩
    have hsw : maskedWordAt block1 widx1.val = streamWord blk pos := by
      unfold streamWord; rw [hb1, hwmod]
    split
    · rename_i hltP
      have hltP' : maskedWordAt block1 widx1.val < AspisV2Wrap4.aspis_core.field.P := by
        change (maskedWordAt block1 widx1.val).val < (AspisV2Wrap4.aspis_core.field.P).val
        rw [hP, hsw]; exact hltP
      let a : Array Std.U32 10#usize :=
        Array.from (out.val.set i.val (streamWord blk pos)) (by rw [List.length_set, out.property])
      have hupd : Array.update out i (maskedWordAt block1 widx1.val) = .ok a := by
        unfold Array.update
        have hget : out[i]? = some out.val[i.val] := by
          change out.val[i.val]? = some out.val[i.val]
          exact List.getElem?_eq_getElem hilen
        rw [hget, hsw]
      refine ⟨a, by simp [a, Array.from_val], ?_⟩
      unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
      simp only [Bool.false_eq_true, ite_false]
      have hbind3 : ∀ {α β γ δ : Type _} {x : Result (α × β × γ)} {a : α} {b : β} {c : γ}
          {f : α → β → γ → Result δ}, x = .ok (a, b, c) →
          (do let (u, v, w) ← x; f u v w) = f a b c := by
        intro _ _ _ _ _ _ _ _ _ hx; rw [hx, bind_ok]; rfl
      rw [hbind3 hbranch]
      simp only [lift, hr0, hr1, hr2, hr3, bind_ok]
      change (if maskedWordAt block1 widx1.val < AspisV2Wrap4.aspis_core.field.P then
        Std.bind (Array.update out i (maskedWordAt block1 widx1.val)) fun a =>
          ok (cont (a, ctr1, block1, Std.Usize.wrapping_add widx1 1#usize, true))
        else ok (cont (out, ctr1, block1, Std.Usize.wrapping_add widx1 1#usize, false))) = _
      simp only [hltP', ite_true, hupd, bind_ok]
    · rename_i hgeP
      have hgeP' : ¬ maskedWordAt block1 widx1.val < AspisV2Wrap4.aspis_core.field.P := by
        change ¬ (maskedWordAt block1 widx1.val).val < (AspisV2Wrap4.aspis_core.field.P).val
        rw [hP, hsw]; exact hgeP
      unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
      simp only [Bool.false_eq_true, ite_false]
      have hbind3 : ∀ {α β γ δ : Type _} {x : Result (α × β × γ)} {a : α} {b : β} {c : γ}
          {f : α → β → γ → Result δ}, x = .ok (a, b, c) →
          (do let (u, v, w) ← x; f u v w) = f a b c := by
        intro _ _ _ _ _ _ _ _ _ hx; rw [hx, bind_ok]; rfl
      rw [hbind3 hbranch]
      simp only [lift, hr0, hr1, hr2, hr3, bind_ok]
      change (if maskedWordAt block1 widx1.val < AspisV2Wrap4.aspis_core.field.P then
        Std.bind (Array.update out i (maskedWordAt block1 widx1.val)) fun a =>
          ok (cont (a, ctr1, block1, Std.Usize.wrapping_add widx1 1#usize, true))
        else ok (cont (out, ctr1, block1, Std.Usize.wrapping_add widx1 1#usize, false))) = _
      simp only [hgeP', ite_false]
  rcases halign with ⟨rfl, hmod0, rfl⟩ | ⟨hwlt, hmodw, hctr, hb⟩
  · have hbr :
        (if (8#usize : Std.Usize) = 8#usize then do
          let block2 ← AspisV2Wrap4.note_format_v2.identity_block_24 inst account_seed (ctrOfPos pos) digest
          let ctr2 ← lift (core.num.U32.wrapping_add (ctrOfPos pos) 1#u32)
          ok (ctr2, block2, 0#usize)
        else ok (ctrOfPos pos, block, 8#usize)) =
        .ok ((ctrOfPos pos).wrapping_add 1#u32, blk (ctrOfPos pos), 0#usize) := by
      simp [hblk, lift, core.num.U32.wrapping_add, bind_ok]
      rfl
    obtain ⟨widx2, ha', hb'⟩ := hstep_common ((ctrOfPos pos).wrapping_add 1#u32) (blk (ctrOfPos pos)) 0#usize
      (by decide) (by change 0 = pos % 8; omega) rfl rfl hbr
    exact ⟨_, _, widx2, ha', hb'⟩
  · have hne8 : widx ≠ 8#usize := by
      intro h; subst h; change (8 : Nat) < 8 at hwlt; omega
    have hbr :
        (if widx = 8#usize then do
          let block2 ← AspisV2Wrap4.note_format_v2.identity_block_24 inst account_seed ctr digest
          let ctr2 ← lift (core.num.U32.wrapping_add ctr 1#u32)
          ok (ctr2, block2, 0#usize)
        else ok (ctr, block, widx)) = .ok (ctr, block, widx) := by
      simp [hne8]
    obtain ⟨widx2, ha', hb'⟩ := hstep_common ctr block widx hwlt hmodw.symm hb hctr hbr
    exact ⟨_, _, widx2, ha', hb'⟩

/-- Inner-loop termination: if the stream contains a canonical word (`< 2^31 - 1`) within `fuel` steps
    from `pos`, `derive_identity_key_24_with_digest_loop0_loop0` terminates in `.ok`, writes that canonical
    limb at `out[i]`, preserves all limbs `j < i`, and preserves `StreamAligned`. -/
theorem derive_identity_key_inner_terminates {D : Type}
    (inst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (account_seed : Array Std.U8 32#usize) (digest : D)
    (blk : Std.U32 → Array Std.U8 32#usize)
    (hblk : ∀ c, AspisV2Wrap4.note_format_v2.identity_block_24 inst account_seed c digest = .ok (blk c))
    (i : Std.Usize) (hi : i.val < 10) :
    ∀ (fuel : Nat) (out : Array Std.U32 10#usize) (ctr : Std.U32)
      (block : Array Std.U8 32#usize) (widx : Std.Usize) (pos : Nat),
      StreamAligned blk ctr block widx pos →
      (∃ k ≤ fuel, (streamWord blk (pos + k)).val < 2147483647) →
      ∃ (out' : Array Std.U32 10#usize) (ctr' : Std.U32)
        (block' : Array Std.U8 32#usize) (widx' : Std.Usize) (pos' : Nat),
        AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0
          inst account_seed digest out ctr block widx i false = .ok (out', ctr', block', widx') ∧
        StreamAligned blk ctr' block' widx' pos' ∧
        pos' ≤ pos + fuel + 1 ∧
        (out'.val[i.val]!).val < 2147483647 ∧
        (∀ j : Nat, j < i.val → out'.val[j]! = out.val[j]!) := by
  intro fuel
  induction fuel with
  | zero =>
    intro out ctr block widx pos halign ⟨k, hk, hcan⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Nat.add_zero] at hcan
    obtain ⟨ctr1, block1, widx2, halign1, hbody⟩ :=
      derive_identity_key_inner_step inst account_seed digest blk hblk i hi out ctr block widx pos halign
    simp only [hcan, ite_true] at hbody
    obtain ⟨a, haval, hbody⟩ := hbody
    have h10 : (10#usize).val = 10 := rfl
    have hilen : i.val < out.val.length := by rw [out.property, h10]; exact hi
    refine ⟨a, ctr1, block1, widx2, pos + 1, ?_, halign1, le_refl _, ?_, ?_⟩
    · unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0
      rw [loop]
      dsimp only
      rw [hbody, bind_ok]
      dsimp only
      conv_lhs => rw [loop]
      dsimp only
      have hdone :
          AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
            inst account_seed digest i a ctr1 block1 widx2 true =
          .ok (.done (a, ctr1, block1, widx2)) := by
        unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
        simp only [ite_true]
      rw [hdone, bind_ok]
    · have hilen_set : i.val < (out.val.set i.val (streamWord blk pos)).length := by
        rw [List.length_set]; exact hilen
      rw [haval, getElem!_pos _ i.val hilen_set, List.getElem_set_self hilen_set]
      exact hcan
    · intro j hj
      have hjlen : j < out.val.length := by rw [out.property, h10]; omega
      have hjlen_set : j < (out.val.set i.val (streamWord blk pos)).length := by
        rw [List.length_set]; exact hjlen
      rw [haval, getElem!_pos _ j hjlen_set, List.getElem_set_ne (by omega), getElem!_pos _ j hjlen]
  | succ fuel ih =>
    intro out ctr block widx pos halign ⟨k, hk, hcan⟩
    obtain ⟨ctr1, block1, widx2, halign1, hbody⟩ :=
      derive_identity_key_inner_step inst account_seed digest blk hblk i hi out ctr block widx pos halign
    by_cases hnow : (streamWord blk pos).val < 2147483647
    · simp only [hnow, ite_true] at hbody
      obtain ⟨a, haval, hbody⟩ := hbody
      have h10 : (10#usize).val = 10 := rfl
      have hilen : i.val < out.val.length := by rw [out.property, h10]; exact hi
      refine ⟨a, ctr1, block1, widx2, pos + 1, ?_, halign1, by omega, ?_, ?_⟩
      · unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0
        rw [loop]
        dsimp only
        rw [hbody, bind_ok]
        dsimp only
        conv_lhs => rw [loop]
        dsimp only
        have hdone :
            AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
              inst account_seed digest i a ctr1 block1 widx2 true =
            .ok (.done (a, ctr1, block1, widx2)) := by
          unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
          simp only [ite_true]
        rw [hdone, bind_ok]
      · have hilen_set : i.val < (out.val.set i.val (streamWord blk pos)).length := by
          rw [List.length_set]; exact hilen
        rw [haval, getElem!_pos _ i.val hilen_set, List.getElem_set_self hilen_set]
        exact hnow
      · intro j hj
        have hjlen : j < out.val.length := by rw [out.property, h10]; omega
        have hjlen_set : j < (out.val.set i.val (streamWord blk pos)).length := by
          rw [List.length_set]; exact hjlen
        rw [haval, getElem!_pos _ j hjlen_set, List.getElem_set_ne (by omega), getElem!_pos _ j hjlen]
    · simp only [hnow, ite_false] at hbody
      have hkpos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0; simp only [Nat.add_zero] at hcan; exact hnow hcan
      obtain ⟨out', ctr', block', widx', pos', hrest, halign', hpos', hi_can, hpres⟩ :=
        ih out ctr1 block1 widx2 (pos + 1) halign1
          ⟨k - 1, by omega, by rwa [show pos + 1 + (k - 1) = pos + k by omega]⟩
      refine ⟨out', ctr', block', widx', pos', ?_, halign', by omega, hi_can, hpres⟩
      unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0
      rw [loop.eq_1]
      dsimp only
      rw [hbody, bind_ok]
      exact hrest

/-- Outer-loop total termination + canonicality (standard axioms ONLY, zero `zeroize` axioms!):
    whenever the `Digest32` provider is total on `identity_block_24` and its word stream contains
    at least 10 canonical (`< 2^31 - 1`) 31-bit words at strictly increasing positions `ks 0 < ... < ks 9`,
    `derive_identity_key_24_with_digest_loop0` terminates with `.ok (out, block1)` and `DigestCanonical out`. -/
theorem derive_identity_key_24_with_digest_loop0_total {D : Type}
    (inst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (account_seed : Array Std.U8 32#usize) (digest : D)
    (blk : Std.U32 → Array Std.U8 32#usize)
    (hblk : ∀ c, AspisV2Wrap4.note_format_v2.identity_block_24 inst account_seed c digest = .ok (blk c))
    (ks : Fin 10 → Nat) (hmono : StrictMono ks)
    (hcan : ∀ j : Fin 10, (streamWord blk (ks j)).val < 2147483647) :
    ∃ (out : Array Std.U32 10#usize) (block1 : Array Std.U8 32#usize),
      AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0
        inst account_seed digest (Array.repeat 10#usize AspisV2Wrap4.aspis_core.field.M31.ZERO)
        0#u32 (Array.repeat 32#usize 0#u8) 8#usize 0#usize = .ok (out, block1) ∧
      DigestCanonical out := by
  have hgo : ∀ (rem : Nat) (i : Std.Usize) (out : Array Std.U32 10#usize)
      (ctr : Std.U32) (block : Array Std.U8 32#usize) (widx : Std.Usize) (pos : Nat),
      i.val + rem = 10 →
      StreamAligned blk ctr block widx pos →
      (∀ j : Fin 10, i.val ≤ j.val → pos ≤ ks j) →
      (∀ j : Nat, j < i.val → (out.val[j]!).val < 2147483647) →
      ∃ (out' : Array Std.U32 10#usize) (block' : Array Std.U8 32#usize),
        AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0
          inst account_seed digest out ctr block widx i = .ok (out', block') ∧
        (∀ j : Nat, j < 10 → (out'.val[j]!).val < 2147483647) := by
    intro rem
    induction rem with
    | zero =>
      intro i out ctr block widx pos hi _ _ hprev
      have hge : ¬ i < 10#usize := by change ¬ i.val < 10; omega
      refine ⟨out, block, ?_, fun j hj => hprev j (by omega)⟩
      unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0
      rw [loop.eq_1]
      unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0.body
      simp [hge]
    | succ rem ih =>
      intro i out ctr block widx pos hi halign hpos_le hprev
      have hilt : i.val < 10 := by omega
      have hilt_u : i < 10#usize := hilt
      let fi : Fin 10 := ⟨i.val, hilt⟩
      have hpos_fi : pos ≤ ks fi := hpos_le fi (le_refl _)
      let fuel := ks fi - pos
      obtain ⟨out1, ctr1, block1, widx1, pos1, hinner, halign1, hpos1, hi_can, hpres⟩ :=
        derive_identity_key_inner_terminates inst account_seed digest blk hblk i hilt
          fuel out ctr block widx pos halign
          ⟨fuel, le_refl _, by rw [show pos + fuel = ks fi by omega]; exact hcan fi⟩
      have hi1_val : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Std.Usize.wrapping_add_val_eq]
        have hsz : i.val + 1 < UScalar.size .Usize := by
          rw [UScalar.size]; exact V2.ProverRefine4.usize_lt_pow_big _ (by omega)
        exact Nat.mod_eq_of_lt hsz
      have hpos1_le : ∀ j : Fin 10, (Std.Usize.wrapping_add i 1#usize).val ≤ j.val → pos1 ≤ ks j := by
        intro j hj
        have hlt_fin : fi < j := by change i.val < j.val; omega
        have hstrict := hmono hlt_fin
        omega
      have hprev1 : ∀ j : Nat, j < (Std.Usize.wrapping_add i 1#usize).val → (out1.val[j]!).val < 2147483647 := by
        intro j hj
        rw [hi1_val] at hj
        by_cases hltj : j < i.val
        · rw [hpres j hltj]; exact hprev j hltj
        · have hjeq : j = i.val := by omega
          subst hjeq; exact hi_can
      obtain ⟨out', block', hrest, hpost⟩ :=
        ih (Std.Usize.wrapping_add i 1#usize) out1 ctr1 block1 widx1 pos1
          (by omega) halign1 hpos1_le hprev1
      refine ⟨out', block', ?_, hpost⟩
      have hbody_outer :
          AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0.body
            inst account_seed digest out ctr block widx i =
          .ok (.cont (out1, ctr1, block1, widx1, Std.Usize.wrapping_add i 1#usize)) := by
        unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0.body
        simp only [hilt_u, ite_true, hinner, bind_ok, lift]
        rfl
      unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0
      rw [loop]
      dsimp only
      rw [hbody_outer, bind_ok]
      exact hrest
  obtain ⟨out, block1, hrun, hpost⟩ :=
    hgo 10 0#usize (Array.repeat 10#usize AspisV2Wrap4.aspis_core.field.M31.ZERO)
      0#u32 (Array.repeat 32#usize 0#u8) 8#usize 0
      (by decide) (Or.inl ⟨rfl, rfl, rfl⟩) (fun j _ => Nat.zero_le _) (fun j hj => by change j < 0 at hj; omega)
  refine ⟨out, block1, hrun, ?_⟩
  intro j
  have hjlen : j.val < out.val.length := by rw [out.property]; exact j.isLt
  have h := hpost j.val j.isLt
  rw [getElem!_pos out.val j.val hjlen] at h
  unfold P24; exact h

/-- Full totality + canonicality of `derive_identity_key_24_with_digest`:
    under a total `Digest32` provider whose counter stream contains at least 10 canonical
    31-bit words and total `zeroize` on `[u8; 32]`, `derive_identity_key_24_with_digest`
    terminates in `.ok out` with `DigestCanonical out`. -/
theorem derive_identity_key_24_with_digest_total {D : Type}
    (inst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (account_seed : Array Std.U8 32#usize) (digest : D)
    (blk : Std.U32 → Array Std.U8 32#usize)
    (hblk : ∀ c, AspisV2Wrap4.note_format_v2.identity_block_24 inst account_seed c digest = .ok (blk c))
    (ks : Fin 10 → Nat) (hmono : StrictMono ks)
    (hcan : ∀ j : Fin 10, (streamWord blk (ks j)).val < 2147483647)
    (hzero : ∀ b : Array Std.U8 32#usize, ∃ b',
      AspisV2Wrap4.Array.Insts.ZeroizeZeroize.zeroize
        (AspisV2Wrap4.zeroize.Zeroize.Blanket AspisV2Wrap4.U8.Insts.ZeroizeDefaultIsZeroes) b = .ok b') :
    ∃ out, AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest inst account_seed digest = .ok out ∧
      DigestCanonical out := by
  obtain ⟨out, block1, hloop, hcanon⟩ :=
    derive_identity_key_24_with_digest_loop0_total inst account_seed digest blk hblk ks hmono hcan
  obtain ⟨b', hb'⟩ := hzero block1
  refine ⟨out, ?_, hcanon⟩
  unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest
  simp only [hloop, bind_ok, hb', Aeneas.Std.uncurry]

/-- Constant all-`0xff` `Digest32` provider (every 31-bit masked word equals `P = 2^31 - 1`). -/
def allFFDigest32 : AspisV2Wrap4.aspis_core.digest.Digest32 Unit where
  coremarkerCopyInst := { cloneInst := { clone := fun _ => .ok () } }
  digest := fun _ _ => .ok (Array.repeat 32#usize 255#u8)
  digest_into := fun _ _ _ => .ok (Array.repeat 32#usize 255#u8)

/-- Necessity counterexample: under `allFFDigest32` (zero canonical words in the stream),
    `derive_identity_key_24_with_digest` never returns `.ok out`, proving the 10-canonical-word
    hypothesis of `derive_identity_key_24_with_digest_total` is mathematically necessary. -/
theorem derive_identity_key_24_with_digest_not_total_all_ff
    (account_seed : Array Std.U8 32#usize) :
    ∀ out, AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest allFFDigest32 account_seed () ≠ .ok out := by
  intro out hrun
  unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest at hrun
  dsimp only at hrun
  obtain ⟨⟨out1, block1⟩, houter, _⟩ := result_bind_eq_ok hrun
  unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0 at houter
  rw [loop.eq_1] at houter
  obtain ⟨cf, hbody0, _⟩ := result_bind_eq_ok houter
  unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0.body at hbody0
  simp only [show (0#usize : Std.Usize) < 10#usize by decide, ite_true] at hbody0
  obtain ⟨⟨o1, c1, b1, w1⟩, hinner, _⟩ := result_bind_eq_ok hbody0
  have hblk : ∀ c, AspisV2Wrap4.note_format_v2.identity_block_24 allFFDigest32 account_seed c () =
      .ok (Array.repeat 32#usize 255#u8) := by
    intro c; rw [identity_block_24_spec]; rfl
  have hff_word : ∀ w, w < 8 → (maskedWordAt (Array.repeat 32#usize 255#u8) w).val = 2147483647 := by
    intro w hw
    have hget : ∀ k, k < 32 → (Array.repeat 32#usize 255#u8).val[k]! = 255#u8 := by
      intro k hk
      have hlen : k < (Array.repeat 32#usize 255#u8).val.length := by
        rw [(Array.repeat 32#usize 255#u8).property]; exact hk
      rw [getElem!_pos _ k hlen]
      simp only [Array.repeat_val, List.getElem_replicate]
    unfold maskedWordAt
    rw [hget (4 * w) (by omega), hget (4 * w + 1) (by omega),
        hget (4 * w + 2) (by omega), hget (4 * w + 3) (by omega)]
    decide
  have hinv := loop_invariant
    (body := fun (ist : (Array Std.U32 10#usize) × Std.U32 × (Array Std.U8 32#usize) × Std.Usize × Bool) =>
      AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
        allFFDigest32 account_seed () 0#usize ist.1 ist.2.1 ist.2.2.1 ist.2.2.2.1 ist.2.2.2.2)
    (P := fun ist => ist.2.2.2.2 = false ∧ ∃ pos, StreamAligned (fun _ => Array.repeat 32#usize 255#u8) ist.2.1 ist.2.2.1 ist.2.2.2.1 pos)
    (Q := fun _ => False)
    (by
      rintro ⟨o, c, b, w, acc⟩ ⟨o', c', b', w', acc'⟩ ⟨rfl, pos, halign⟩ hstep
      dsimp only at hstep ⊢
      obtain ⟨c1, b1, w2, halign1, hbody⟩ :=
        derive_identity_key_inner_step allFFDigest32 account_seed () (fun _ => Array.repeat 32#usize 255#u8)
          hblk 0#usize (by decide) o c b w pos halign
      have hge : ¬ (streamWord (fun _ => Array.repeat 32#usize 255#u8) pos).val < 2147483647 := by
        unfold streamWord; rw [hff_word (pos % 8) (Nat.mod_lt _ (by decide))]; omega
      simp only [hge, ite_false] at hbody
      rw [hbody] at hstep
      have h' := Result.ok_injective hstep
      injection h' with h'
      rcases Prod.mk.inj h' with ⟨_, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, pos + 1, halign1⟩)
    (by
      rintro ⟨o, c, b, w, acc⟩ r ⟨rfl, pos, halign⟩ hstep
      dsimp only at hstep
      obtain ⟨c1, b1, w2, _, hbody⟩ :=
        derive_identity_key_inner_step allFFDigest32 account_seed () (fun _ => Array.repeat 32#usize 255#u8)
          hblk 0#usize (by decide) o c b w pos halign
      have hge : ¬ (streamWord (fun _ => Array.repeat 32#usize 255#u8) pos).val < 2147483647 := by
        unfold streamWord; rw [hff_word (pos % 8) (Nat.mod_lt _ (by decide))]; omega
      simp only [hge, ite_false] at hbody
      rw [hbody] at hstep
      have h' := Result.ok_injective hstep
      cases h')
    (_, 0#u32, _, 8#usize, false) (o1, c1, b1, w1)
    ⟨rfl, 0, Or.inl ⟨rfl, rfl, rfl⟩⟩ hinner
  exact hinv

/-- Under a uniform random oracle, the union bound on failing to find 10 canonical 31-bit words
    within the first two 32-byte blocks (16 words, i.e. at least 7 rejections out of 16) is
    `C(16, 7) / (2^31)^7 < 2^-203`. -/
theorem derive_identity_key_ro_fail_lt_2_neg_203 :
    (Nat.choose 16 7 : ℝ) / ((2 : ℝ) ^ 31) ^ 7 < 1 / (2 : ℝ) ^ 203 := by
  have h16 : Nat.choose 16 7 = 11440 := by decide
  rw [h16]
  norm_num

/-- Partial correctness of `derive_identity_key_24_with_digest` (retained for backward compatibility). -/
theorem derive_identity_key_24_with_digest_canonical {D : Type}
    (inst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (account_seed : Array Std.U8 32#usize) (digest : D)
    (out : Array Std.U32 10#usize)
    (hrun : AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest inst account_seed digest = .ok out) :
    DigestCanonical out := by
  unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest at hrun
  obtain ⟨⟨out1, block1⟩, houter, hrest⟩ := result_bind_eq_ok hrun
  obtain ⟨_, _, hfin⟩ := result_bind_eq_ok hrest
  have hout_eq : out1 = out := Result.ok_injective hfin
  subst hout_eq
  have hinner_pres : ∀ (i : Std.Usize) (hi : i.val < 10)
      (o o' : Array Std.U32 10#usize) (c c' : Std.U32)
      (b b' : Array Std.U8 32#usize) (w w' : Std.Usize) (acc acc' : Bool),
      (∀ j : Nat, j < i.val → (o.val[j]!).val < 2147483647) →
      (acc = true → (o.val[i.val]!).val < 2147483647) →
      (AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
          inst account_seed digest i o c b w acc = .ok (.cont (o', c', b', w', acc')) →
        (∀ j : Nat, j < i.val → (o'.val[j]!).val < 2147483647) ∧
        (acc' = true → (o'.val[i.val]!).val < 2147483647)) ∧
      (AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
          inst account_seed digest i o c b w acc = .ok (.done (o', c', b', w')) →
        ∀ j : Nat, j < i.val + 1 → (o'.val[j]!).val < 2147483647) := by
    intro i hi o o' c c' b b' w w' acc acc' hprev hacc_inv
    unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
    by_cases ha : acc = true
    · subst ha; simp only [ite_true]
      constructor
      · intro h; cases Result.ok_injective h
      · intro h
        have h' := Result.ok_injective h
        injection h' with h'
        rcases Prod.mk.inj h' with ⟨rfl, _⟩
        intro j hj
        by_cases hlt : j < i.val
        · exact hprev j hlt
        · have hjeq : j = i.val := by omega
          subst hjeq; exact hacc_inv rfl
    · have hfalse : acc = false := Bool.eq_false_iff.mpr ha
      subst hfalse; simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro hstep
        obtain ⟨⟨_, _, _⟩, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep
        obtain ⟨v0, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        obtain ⟨v1, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        obtain ⟨v2, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        obtain ⟨v3, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        split at hstep
        · rename_i hltP
          obtain ⟨a, hupd, hstep⟩ := result_bind_eq_ok hstep
          have h' := Result.ok_injective hstep
          injection h' with h'
          rcases Prod.mk.inj h' with ⟨rfl, _⟩
          have h10 : (10#usize).val = 10 := rfl
          have hilen : i.val < o.val.length := by rw [o.property, h10]; exact hi
          let maskedVal : Std.U32 :=
            (((UScalar.cast .U32 v0 ||| Std.U32.wrapping_shl (UScalar.cast .U32 v1) 8#u32) |||
               Std.U32.wrapping_shl (UScalar.cast .U32 v2) 16#u32) |||
              Std.U32.wrapping_shl (UScalar.cast .U32 v3) 24#u32) &&& 2147483647#u32
          have ha_val : a.val = o.val.set i.val maskedVal := by
            unfold Array.update at hupd
            have hget : o[i]? = some o.val[i.val] := by
              change o.val[i.val]? = some o.val[i.val]; exact List.getElem?_eq_getElem hilen
            rw [hget] at hupd
            rw [← Result.ok_injective hupd, Array.from_val]
          have hP : (AspisV2Wrap4.aspis_core.field.P).val = 2147483647 := by
            unfold AspisV2Wrap4.aspis_core.field.P; decide
          have hm : maskedVal.val < 2147483647 := by
            change maskedVal.val < (AspisV2Wrap4.aspis_core.field.P).val at hltP
            rwa [hP] at hltP
          constructor
          · intro j hj
            have hjlen0 : j < o.val.length := by rw [o.property, h10]; omega
            have hjlen_set : j < (o.val.set i.val maskedVal).length := by rw [List.length_set]; exact hjlen0
            rw [ha_val, getElem!_pos _ j hjlen_set, List.getElem_set_ne (by omega)]
            have hpj := hprev j hj; rwa [getElem!_pos _ j hjlen0] at hpj
          · intro _
            have hilen_set : i.val < (o.val.set i.val maskedVal).length := by rw [List.length_set]; exact hilen
            rw [ha_val, getElem!_pos _ i.val hilen_set, List.getElem_set_self hilen_set]; exact hm
        · have h' := Result.ok_injective hstep
          injection h' with h'
          rcases Prod.mk.inj h' with ⟨rfl, _, _, _, rfl⟩
          exact ⟨hprev, fun h => Bool.noConfusion h⟩
      · intro hstep
        obtain ⟨⟨_, _, _⟩, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep
        obtain ⟨_, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        obtain ⟨_, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        obtain ⟨_, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        obtain ⟨_, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep; have hstep := lift_bind_eq_ok hstep
        split at hstep
        · obtain ⟨_, _, hstep⟩ := result_bind_eq_ok hstep; cases Result.ok_injective hstep
        · cases Result.ok_injective hstep
  have hinv := loop_invariant
    (body := fun (st : (Array Std.U32 10#usize) × Std.U32 × (Array Std.U8 32#usize) × Std.Usize × Std.Usize) =>
      AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0.body
        inst account_seed digest st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2)
    (P := fun st => st.2.2.2.2.val ≤ 10 ∧ ∀ j : Nat, j < st.2.2.2.2.val → (st.1.val[j]!).val < 2147483647)
    (Q := fun r => ∀ j : Nat, j < 10 → (r.1.val[j]!).val < 2147483647)
    (by
      rintro ⟨o, c, b, w, idx⟩ ⟨o', c', b', w', idx'⟩ ⟨hle, hprev⟩ hstep
      dsimp only at hle hprev hstep ⊢
      unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0.body at hstep
      by_cases hlt : idx < 10#usize
      · have hlt_nat : idx.val < 10 := hlt
        simp only [hlt, ite_true] at hstep
        obtain ⟨⟨o1, c1, b1, w1⟩, hinner, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep
        have h' := Result.ok_injective hstep; injection h' with h'
        rcases Prod.mk.inj h' with ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hidx1 : (Std.Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
          rw [Std.Usize.wrapping_add_val_eq]
          have hlt_sz : idx.val + 1 < UScalar.size .Usize := by
            rw [UScalar.size]; exact V2.ProverRefine4.usize_lt_pow_big (idx.val + 1) (by omega)
          exact Nat.mod_eq_of_lt hlt_sz
        have hpost := loop_invariant
          (body := fun (ist : (Array Std.U32 10#usize) × Std.U32 × (Array Std.U8 32#usize) × Std.Usize × Bool) =>
            AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
              inst account_seed digest idx ist.1 ist.2.1 ist.2.2.1 ist.2.2.2.1 ist.2.2.2.2)
          (P := fun ist => (∀ j : Nat, j < idx.val → (ist.1.val[j]!).val < 2147483647) ∧
            (ist.2.2.2.2 = true → (ist.1.val[idx.val]!).val < 2147483647))
          (Q := fun ir => ∀ j : Nat, j < idx.val + 1 → (ir.1.val[j]!).val < 2147483647)
          (fun ist ist' hP hb => (hinner_pres idx hlt_nat ist.1 ist'.1 ist.2.1 ist'.2.1 ist.2.2.1 ist'.2.2.1 ist.2.2.2.1 ist'.2.2.2.1 ist.2.2.2.2 ist'.2.2.2.2 hP.1 hP.2).1 hb)
          (fun ist ir hP hb => (hinner_pres idx hlt_nat ist.1 ir.1 ist.2.1 ir.2.1 ist.2.2.1 ir.2.2.1 ist.2.2.2.1 ir.2.2.2 ist.2.2.2.2 false hP.1 hP.2).2 hb)
          (o, c, b, w, false) (_, _, _, _)
          ⟨hprev, fun h => Bool.noConfusion h⟩ hinner
        refine ⟨by rw [hidx1]; omega, fun j hj => by rw [hidx1] at hj; exact hpost j hj⟩
      · simp only [hlt, ite_false] at hstep; cases Result.ok_injective hstep)
    (by
      rintro ⟨o, c, b, w, idx⟩ ⟨o', b'⟩ ⟨hle, hprev⟩ hstep
      dsimp only at hle hprev hstep ⊢
      unfold AspisV2Wrap4.note_format_v2.derive_identity_key_24_with_digest_loop0.body at hstep
      by_cases hlt : idx < 10#usize
      · simp only [hlt, ite_true] at hstep
        obtain ⟨⟨_, _, _, _⟩, _, hstep⟩ := result_bind_eq_ok hstep
        simp only [lift, bind_ok] at hstep
        cases Result.ok_injective hstep
      · have hge : 10 ≤ idx.val := by change ¬ idx.val < (10#usize).val at hlt; scalar_tac
        have heq10 : idx.val = 10 := by omega
        simp only [hlt, ite_false] at hstep
        have h' := Result.ok_injective hstep; injection h' with h'
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        simpa [heq10] using hprev)
    (_, 0#u32, _, 8#usize, 0#usize) (out1, block1)
    ⟨by decide, fun j hj => by change j < 0 at hj; omega⟩ houter
  intro j
  have hjlen : j.val < out1.val.length := by rw [out1.property]; exact j.isLt
  have h := hinv j.val j.isLt
  rw [getElem!_pos out1.val j.val hjlen] at h
  unfold P24; exact h

/-! ## 3. `HostDigest24`, `rpc_bridge`, `envelope_v2`, `local_payment_v2`, and `browser_payment_v2` Specs -/

/-- `HostDigest24` invokes pinned `V2-PIN-5` `AspisV2Prover.aspis_prover.host_hashv` directly (zero arrow types, zero new axioms). -/
theorem hostDigest24_digest_spec (parts : Slice (Slice Std.U8)) :
    AspisV2Wrap4.note_format_v2.HostDigest24.Insts.Aspis_coreDigestDigest32.digest () parts =
      _root_.aspis_prover.host_hashv parts :=
  rfl

theorem bridge24_new_spec :
    AspisV2Wrap4.rpc_bridge.Bridge24.new = .ok () :=
  rfl

theorem validate_owned_account_24_spec (is_null owner_matches : Bool) (data_len : Std.Usize) :
    AspisV2Wrap4.local_payment_v2.validate_owned_account_24 is_null owner_matches data_len =
      .ok (if is_null then .Err .NotFound
           else if !owner_matches then .Err .OwnerMismatch
           else if data_len.val > 1000000 then .Err .DataTooLarge
           else .Ok ()) := by
  unfold AspisV2Wrap4.local_payment_v2.validate_owned_account_24 AspisV2Wrap4.local_payment_v2.MAX_RPC_ACCOUNT_DATA_BYTES
  cases is_null <;> cases owner_matches
  · simp
  · by_cases h : data_len > 1000000#usize
    · have h' : data_len.val > 1000000 := h
      simp [h, h']
    · have h' : ¬ data_len.val > 1000000 := h
      simp [h, h']
  · simp
  · simp

theorem validate_multiple_accounts_len_24_spec (expected got : Std.Usize) :
    AspisV2Wrap4.local_payment_v2.validate_multiple_accounts_len_24 expected got =
      .ok (if got = expected then .Ok () else .Err .LengthMismatch) := by
  unfold AspisV2Wrap4.local_payment_v2.validate_multiple_accounts_len_24
  by_cases h : got = expected <;> simp [h]

theorem reserve_nonce_accepted_24_spec (response_ok response_val : Bool) :
    AspisV2Wrap4.local_payment_v2.reserve_nonce_accepted_24 response_ok response_val =
      .ok (response_ok && response_val) := by
  unfold AspisV2Wrap4.local_payment_v2.reserve_nonce_accepted_24
  cases response_ok <;> simp

theorem fixed_8_lane_order_24_spec :
    AspisV2Wrap4.local_payment_v2.fixed_8_lane_order_24 =
      .ok (Array.make 8#usize [0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8]) :=
  rfl

theorem select_sweep_mode_24_spec (parallel : Bool) :
    AspisV2Wrap4.browser_payment_v2.select_sweep_mode_24 parallel =
      .ok (if parallel then .Parallel else .Sequential) := by
  unfold AspisV2Wrap4.browser_payment_v2.select_sweep_mode_24
  cases parallel <;> rfl

theorem sweep_with_host_24_ok_spec {S : Type _}
    (sInst : AspisV2Wrap4.browser_payment_v2.SweepHost24 S) (host host1 : S)
    (phase : Std.U8) (packed salt : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
    (hrun : sInst.run_sweep host phase packed salt = .ok (.Ok out, host1)) :
    AspisV2Wrap4.browser_payment_v2.sweep_with_host_24 sInst host phase packed salt =
      .ok (.Ok out, host1) := by
  unfold AspisV2Wrap4.browser_payment_v2.sweep_with_host_24
  simp only [hrun, bind_ok]
  rfl

theorem sweep_with_host_24_err_spec {S : Type _}
    (sInst : AspisV2Wrap4.browser_payment_v2.SweepHost24 S) (host host1 : S)
    (phase : Std.U8) (packed salt : Slice Std.U8)
    (hrun : sInst.run_sweep host phase packed salt = .ok (.Err (), host1)) :
    AspisV2Wrap4.browser_payment_v2.sweep_with_host_24 sInst host phase packed salt =
      .ok (.Err .Semantic, host1) := by
  unfold AspisV2Wrap4.browser_payment_v2.sweep_with_host_24
  simp only [hrun, bind_ok]
  rfl

theorem browser_prover_adapter_24_prove_spec {B : Type _}
    (bInst : AspisV2Wrap4.browser_payment_v2.NonceProverBackend24 B)
    (parallel : Bool) (backend : B)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (variant : AspisV2Wrap4.aspis_r1_cost_probe.transport.Variant) :
    (AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24 bInst).prove
      { parallel := parallel, backend := backend } stmt tr variant =
      (do
        let (r, t) ← bInst.prove_with_mode backend stmt tr variant (if parallel then .Parallel else .Sequential)
        ok (r, { parallel := parallel, backend := t })) := by
  change AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24.prove
    bInst { parallel := parallel, backend := backend } stmt tr variant = _
  unfold AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24.prove
  rw [select_sweep_mode_24_spec, bind_ok]

theorem check_bytes32_eq_loop_spec (a b : Array Std.U8 32#usize) :
    ∀ k : Nat, k ≤ 32 → ∀ (eq : Bool) (i : Std.Usize),
      i.val + k = 32 →
      AspisV2Wrap4.local_payment_v2.check_bytes32_eq_loop a b eq i =
        .ok (eq && decide (∀ j : Nat, i.val ≤ j → j < 32 → a.val[j]! = b.val[j]!)) := by
  intro k
  induction k with
  | zero =>
    intro _ eq i hi
    unfold AspisV2Wrap4.local_payment_v2.check_bytes32_eq_loop
    rw [loop.eq_1]
    unfold AspisV2Wrap4.local_payment_v2.check_bytes32_eq_loop.body
    have hge : ¬ i < 32#usize := by scalar_tac
    simp only [hge, ite_false, bind_ok]
    congr 1
    have hall : ∀ j : Nat, i.val ≤ j → j < 32 → a.val[j]! = b.val[j]! := fun j h1 h2 => by omega
    rw [decide_eq_true hall, Bool.and_true]
  | succ k ih =>
    intro hle eq i hi
    unfold AspisV2Wrap4.local_payment_v2.check_bytes32_eq_loop
    rw [loop.eq_1]
    have hlt : i < 32#usize := by scalar_tac
    have hilen_a : i.val < a.val.length := by rw [a.property]; scalar_tac
    have hilen_b : i.val < b.val.length := by rw [b.property]; scalar_tac
    have hra : Array.index_usize a i = .ok (a.val[i.val]) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hilen_a]
    have hrb : Array.index_usize b i = .ok (b.val[i.val]) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hilen_b]
    have hi1_val : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Std.Usize.wrapping_add_val_eq]
      have hlt_sz : i.val + 1 < UScalar.size .Usize := by
        rw [UScalar.size]; exact V2.ProverRefine4.usize_lt_pow_big (i.val + 1) (by omega)
      exact Nat.mod_eq_of_lt hlt_sz
    have hbody_eq :
        AspisV2Wrap4.local_payment_v2.check_bytes32_eq_loop.body a b eq i =
          .ok (ControlFlow.cont (if a.val[i.val] != b.val[i.val] then false else eq,
            i.wrapping_add 1#usize)) := by
      unfold AspisV2Wrap4.local_payment_v2.check_bytes32_eq_loop.body
      simp only [hlt, ite_true, hra, hrb, bind_ok, lift]
      by_cases hne : a.val[i.val] != b.val[i.val] <;> simp [hne]
    dsimp only
    rw [hbody_eq, bind_ok]
    change AspisV2Wrap4.local_payment_v2.check_bytes32_eq_loop a b
        (if a.val[i.val] != b.val[i.val] then false else eq) (i.wrapping_add 1#usize) = _
    rw [ih (by omega) _ _ (by omega)]
    congr 1
    rw [hi1_val]
    have ha_get : a.val[i.val]! = a.val[i.val] := getElem!_pos a.val i.val hilen_a
    have hb_get : b.val[i.val]! = b.val[i.val] := getElem!_pos b.val i.val hilen_b
    by_cases heq : a.val[i.val] = b.val[i.val]
    · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ite_false]
      cases eq
      · simp
      · simp only [Bool.true_and, decide_eq_decide]
        constructor
        · intro h j h1 h2
          by_cases hje : j = i.val
          · subst hje; rw [ha_get, hb_get, heq]
          · exact h j (by omega) h2
        · intro h j h1 h2; exact h j (by omega) h2
    · have hbne : (a.val[i.val] != b.val[i.val]) = true := bne_iff_ne.mpr heq
      simp only [hbne, ite_true, Bool.false_and]
      have hnot : ¬ ∀ j : Nat, i.val ≤ j → j < 32 → a.val[j]! = b.val[j]! := by
        intro h; have := h i.val (le_refl _) (by omega); rw [ha_get, hb_get] at this; exact heq this
      rw [decide_eq_false hnot, Bool.and_false]

theorem check_bytes32_eq_iff (a b : Array Std.U8 32#usize) :
    AspisV2Wrap4.local_payment_v2.check_bytes32_eq a b = .ok (decide (a = b)) := by
  unfold AspisV2Wrap4.local_payment_v2.check_bytes32_eq
  rw [check_bytes32_eq_loop_spec a b 32 (le_refl _) true 0#usize (by simp)]
  apply congrArg Result.ok
  simp only [Bool.true_and, decide_eq_decide]
  constructor
  · intro h
    apply (Array.eq_iff a b).mpr
    apply List.ext_getElem
    · rw [a.property, b.property]
    · intro j hj1 hj2
      have h32 : j < 32 := by rw [a.property] at hj1; exact hj1
      have h' := h j (Nat.zero_le _) h32
      rwa [getElem!_pos a.val j hj1, getElem!_pos b.val j hj2] at h'
  · intro h; subst h; intro j _ _; rfl

theorem check_carrier_digest_24_iff (a b : Array Std.U8 32#usize) :
    AspisV2Wrap4.local_payment_v2.check_carrier_digest_24 a b = .ok (decide (a = b)) := by
  unfold AspisV2Wrap4.local_payment_v2.check_carrier_digest_24
  exact check_bytes32_eq_iff a b

theorem check_digest24_eq_loop_spec (a b : Array Std.U32 10#usize) :
    ∀ k : Nat, k ≤ 10 → ∀ (eq : Bool) (i : Std.Usize),
      i.val + k = 10 →
      AspisV2Wrap4.local_payment_v2.check_digest24_eq_loop a b eq i =
        .ok (eq && decide (∀ j : Nat, i.val ≤ j → j < 10 → a.val[j]! = b.val[j]!)) := by
  intro k
  induction k with
  | zero =>
    intro _ eq i hi
    unfold AspisV2Wrap4.local_payment_v2.check_digest24_eq_loop
    rw [loop.eq_1]
    unfold AspisV2Wrap4.local_payment_v2.check_digest24_eq_loop.body
    have hge : ¬ i < 10#usize := by scalar_tac
    simp only [hge, ite_false, bind_ok]
    congr 1
    have hall : ∀ j : Nat, i.val ≤ j → j < 10 → a.val[j]! = b.val[j]! := fun j h1 h2 => by omega
    rw [decide_eq_true hall, Bool.and_true]
  | succ k ih =>
    intro hle eq i hi
    unfold AspisV2Wrap4.local_payment_v2.check_digest24_eq_loop
    rw [loop.eq_1]
    have hlt : i < 10#usize := by scalar_tac
    have hilen_a : i.val < a.val.length := by rw [a.property]; scalar_tac
    have hilen_b : i.val < b.val.length := by rw [b.property]; scalar_tac
    have hra : Array.index_usize a i = .ok (a.val[i.val]) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hilen_a]
    have hrb : Array.index_usize b i = .ok (b.val[i.val]) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hilen_b]
    have hi1_val : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Std.Usize.wrapping_add_val_eq]
      have hlt_sz : i.val + 1 < UScalar.size .Usize := by
        rw [UScalar.size]; exact V2.ProverRefine4.usize_lt_pow_big (i.val + 1) (by omega)
      exact Nat.mod_eq_of_lt hlt_sz
    have hbody_eq :
        AspisV2Wrap4.local_payment_v2.check_digest24_eq_loop.body a b eq i =
          .ok (ControlFlow.cont (if a.val[i.val] != b.val[i.val] then false else eq,
            i.wrapping_add 1#usize)) := by
      unfold AspisV2Wrap4.local_payment_v2.check_digest24_eq_loop.body
      simp only [hlt, ite_true, hra, hrb, bind_ok, lift]
      by_cases hne : a.val[i.val] != b.val[i.val] <;> simp [hne]
    dsimp only
    rw [hbody_eq, bind_ok]
    change AspisV2Wrap4.local_payment_v2.check_digest24_eq_loop a b
        (if a.val[i.val] != b.val[i.val] then false else eq) (i.wrapping_add 1#usize) = _
    rw [ih (by omega) _ _ (by omega)]
    congr 1
    rw [hi1_val]
    have ha_get : a.val[i.val]! = a.val[i.val] := getElem!_pos a.val i.val hilen_a
    have hb_get : b.val[i.val]! = b.val[i.val] := getElem!_pos b.val i.val hilen_b
    by_cases heq : a.val[i.val] = b.val[i.val]
    · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ite_false]
      cases eq
      · simp
      · simp only [Bool.true_and, decide_eq_decide]
        constructor
        · intro h j h1 h2
          by_cases hje : j = i.val
          · subst hje; rw [ha_get, hb_get, heq]
          · exact h j (by omega) h2
        · intro h j h1 h2; exact h j (by omega) h2
    · have hbne : (a.val[i.val] != b.val[i.val]) = true := bne_iff_ne.mpr heq
      simp only [hbne, ite_true, Bool.false_and]
      have hnot : ¬ ∀ j : Nat, i.val ≤ j → j < 10 → a.val[j]! = b.val[j]! := by
        intro h; have := h i.val (le_refl _) (by omega); rw [ha_get, hb_get] at this; exact heq this
      rw [decide_eq_false hnot, Bool.and_false]

theorem check_digest24_eq_iff (a b : Array Std.U32 10#usize) :
    AspisV2Wrap4.local_payment_v2.check_digest24_eq a b = .ok (decide (a = b)) := by
  unfold AspisV2Wrap4.local_payment_v2.check_digest24_eq
  rw [check_digest24_eq_loop_spec a b 10 (le_refl _) true 0#usize (by simp)]
  apply congrArg Result.ok
  simp only [Bool.true_and, decide_eq_decide]
  constructor
  · intro h
    apply (Array.eq_iff a b).mpr
    apply List.ext_getElem
    · rw [a.property, b.property]
    · intro j hj1 hj2
      have h10 : j < 10 := by rw [a.property] at hj1; exact hj1
      have h' := h j (Nat.zero_le _) h10
      rwa [getElem!_pos a.val j hj1, getElem!_pos b.val j hj2] at h'
  · intro h; subst h; intro j _ _; rfl

theorem withdrawal_amount_valid_24_iff (amount input_value : Std.U64) :
    AspisV2Wrap4.local_payment_v2.withdrawal_amount_valid_24 amount input_value =
      .ok (decide (amount.val ≠ 0 ∧ amount.val ≤ input_value.val ∧ amount.val < 1073741824)) := by
  unfold AspisV2Wrap4.local_payment_v2.withdrawal_amount_valid_24
  have hshl : (Std.U64.wrapping_shl 1#u64 30#u32).val = 1073741824 := by decide
  by_cases h0 : amount = 0#u64
  · subst h0; simp
  · have h0v : amount.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
    simp only [h0, ite_false]
    by_cases hgt : amount > input_value
    · have hgt' : ¬ amount.val ≤ input_value.val := by
        change input_value.val < amount.val at hgt; omega
      simp [hgt, hgt']
    · have hle' : amount.val ≤ input_value.val := by
        change ¬ input_value.val < amount.val at hgt; omega
      simp only [hgt, ite_false, lift, bind_ok]
      by_cases hlt : amount < Std.U64.wrapping_shl 1#u64 30#u32
      · have hlt' : amount.val < 1073741824 := by
          change amount.val < (Std.U64.wrapping_shl 1#u64 30#u32).val at hlt; rwa [hshl] at hlt
        simp [hlt, h0v, hle', hlt']
      · have hlt' : ¬ amount.val < 1073741824 := by
          change ¬ amount.val < (Std.U64.wrapping_shl 1#u64 30#u32).val at hlt; rwa [hshl] at hlt
        simp [hlt, hlt']

theorem destination_valid_24_iff (dest vault : Array Std.U8 32#usize)
    (fee : Std.U32) (fee_payout : Array Std.U8 32#usize) :
    AspisV2Wrap4.local_payment_v2.destination_valid_24 dest vault fee fee_payout =
      .ok (decide (dest ≠ vault ∧ (fee.val = 0 ∨ dest ≠ fee_payout))) := by
  unfold AspisV2Wrap4.local_payment_v2.destination_valid_24
  rw [check_bytes32_eq_iff, bind_ok]
  by_cases hv : dest = vault
  · simp [hv]
  · simp only [hv, decide_false, Bool.false_eq_true, ite_false]
    by_cases hf : fee > 0#u32
    · have hf' : fee.val ≠ 0 := by change 0 < fee.val at hf; omega
      simp only [hf, ite_true, check_bytes32_eq_iff, bind_ok]
      by_cases hp : dest = fee_payout <;> simp [hv, hf', hp]
    · have hf' : fee.val = 0 := by change ¬ 0 < fee.val at hf; omega
      simp [hf, hv, hf']

theorem conserves_24_iff (first second fee input : Std.U32) :
    AspisV2Wrap4.aspis_r1_cost_probe.f5w24_prover.client_wallet.conserves first second fee input =
      .ok (decide (first.val + second.val + fee.val = input.val)) := by
  unfold AspisV2Wrap4.aspis_r1_cost_probe.f5w24_prover.client_wallet.conserves
  simp only [lift, bind_ok]
  have hf : (core.convert.num.FromU64U32.from first).val = first.val := by
    change (UScalar.cast .U64 first).val = first.val
    apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  have hs : (core.convert.num.FromU64U32.from second).val = second.val := by
    change (UScalar.cast .U64 second).val = second.val
    apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  have hfe : (core.convert.num.FromU64U32.from fee).val = fee.val := by
    change (UScalar.cast .U64 fee).val = fee.val
    apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  have hi : (core.convert.num.FromU64U32.from input).val = input.val := by
    change (UScalar.cast .U64 input).val = input.val
    apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  have h12 : (Std.U64.wrapping_add (core.convert.num.FromU64U32.from first)
      (core.convert.num.FromU64U32.from second)).val = first.val + second.val := by
    rw [Std.U64.wrapping_add_val_eq, hf, hs]
    exact Nat.mod_eq_of_lt (by have := first.hBounds; have := second.hBounds; scalar_tac)
  have h123 : (Std.U64.wrapping_add (Std.U64.wrapping_add (core.convert.num.FromU64U32.from first)
      (core.convert.num.FromU64U32.from second)) (core.convert.num.FromU64U32.from fee)).val =
      first.val + second.val + fee.val := by
    rw [Std.U64.wrapping_add_val_eq, h12, hfe]
    exact Nat.mod_eq_of_lt (by have := first.hBounds; have := second.hBounds; have := fee.hBounds; scalar_tac)
  congr 1
  simp only [decide_eq_decide]
  constructor
  · intro h; have := congrArg UScalar.val h; rwa [h123, hi] at this
  · intro h; apply UScalar.eq_of_val_eq; rw [h123, hi]; exact h

theorem select_bump_hints_24_spec (plan : AspisV2Wrap4.local_payment_v2.BumpHintsPlan24)
    (c n va v : Std.U8) :
    AspisV2Wrap4.local_payment_v2.select_bump_hints_24 plan c n va v =
      .ok (Array.make 4#usize [c, if plan.need_next_page then n else 0#u8,
        if plan.need_vault_auth then va else 0#u8, if plan.has_custody then v else 0#u8]) := by
  unfold AspisV2Wrap4.local_payment_v2.select_bump_hints_24
  cases plan.need_next_page <;> cases plan.need_vault_auth <;> cases plan.has_custody <;> simp

theorem delivery_digest_24_with_digest_none_spec {D : Type _}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (change_ct : Array Std.U8 152#usize) (digest : D) :
    AspisV2Wrap4.envelope_v2.delivery_digest_24_with_digest dInst none change_ct digest =
      dInst.digest digest
        (Array.to_slice (Array.make 2#usize
          [AspisV2Wrap4.aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_DIGEST_DOMAIN,
           Array.to_slice change_ct])) := by
  unfold AspisV2Wrap4.envelope_v2.delivery_digest_24_with_digest
  simp only [lift, bind_ok]

theorem delivery_digest_24_with_digest_some_spec {D : Type _}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (rec_ct : Array Std.U8 1248#usize) (change_ct : Array Std.U8 152#usize) (digest : D) :
    AspisV2Wrap4.envelope_v2.delivery_digest_24_with_digest dInst (some rec_ct) change_ct digest =
      dInst.digest digest
        (Array.to_slice (Array.make 3#usize
          [AspisV2Wrap4.aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_DIGEST_DOMAIN,
           Array.to_slice rec_ct, Array.to_slice change_ct])) := by
  unfold AspisV2Wrap4.envelope_v2.delivery_digest_24_with_digest
  simp only [lift, bind_ok]

theorem assemble_withdrawal_public_24_spec
    (pool domain : Array Std.U8 32#usize) (anchor_seq : Std.U64)
    (anchor_root nullifier : Array Std.U32 10#usize) (asset_id amount : Std.U32)
    (dest : Array Std.U8 32#usize) (change_cm : Array Std.U32 10#usize)
    (fee : Std.U32) (fee_payout delivery : Array Std.U8 32#usize) :
    AspisV2Wrap4.local_payment_v2.assemble_withdrawal_public_24
      pool domain anchor_seq anchor_root nullifier asset_id amount dest change_cm fee fee_payout delivery =
      .ok { pool := pool, deployment_domain := domain, anchor_sequence := anchor_seq,
            anchor_root := anchor_root, nullifier := nullifier, asset_id := asset_id,
            amount := amount, destination_token_account := dest, change_commitment := change_cm,
            fee_amount := fee, fee_payout_token_account := fee_payout, delivery_digest := delivery } :=
  rfl

theorem assemble_transfer_public_24_spec
    (pool domain : Array Std.U8 32#usize) (anchor_seq : Std.U64)
    (anchor_root nullifier : Array Std.U32 10#usize) (asset_id : Std.U32)
    (rec_cm change_cm : Array Std.U32 10#usize)
    (fee : Std.U32) (fee_payout delivery : Array Std.U8 32#usize) :
    AspisV2Wrap4.local_payment_v2.assemble_transfer_public_24
      pool domain anchor_seq anchor_root nullifier asset_id rec_cm change_cm fee fee_payout delivery =
      .ok { pool := pool, deployment_domain := domain, anchor_sequence := anchor_seq,
            anchor_root := anchor_root, nullifier := nullifier, asset_id := asset_id,
            recipient_commitment := rec_cm, change_commitment := change_cm,
            fee_amount := fee, fee_payout_token_account := fee_payout, delivery_digest := delivery } :=
  rfl

theorem assemble_and_hash_request_24_with_digest_ok_spec {D : Type _}
    (inst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (profile release pool : Array Std.U8 32#usize)
    (lane : Std.U8) (ckpt_seq : Std.U64)
    (payment : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PaymentPublic24)
    (digest : D) (req_bytes : Array Std.U8 429#usize) (req_hash : Array Std.U8 32#usize)
    (henc : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode
      { verifier_profile := profile, verifier_release := release, pool := pool,
        output_lane := lane, checkpoint_sequence := ckpt_seq, payment := payment } = .ok (.Ok req_bytes))
    (hhash : inst.digest digest (Array.to_slice (Array.make 1#usize [Array.to_slice req_bytes])) = .ok req_hash) :
    AspisV2Wrap4.local_payment_v2.assemble_and_hash_request_24_with_digest
      inst profile release pool lane ckpt_seq payment digest =
      .ok (.Ok ({ verifier_profile := profile, verifier_release := release, pool := pool,
                  output_lane := lane, checkpoint_sequence := ckpt_seq, payment := payment }, req_hash)) := by
  unfold AspisV2Wrap4.local_payment_v2.assemble_and_hash_request_24_with_digest
  simp only [henc, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift, hhash]

/-- Fail-closed guard spec for `prepare_finalize_withdrawal_24_with_digest`: any Option D1 change-salt
    mismatch, invalid withdrawal amount, conservation violation, or invalid destination fails closed
    before calling the trace builder. -/
theorem prepare_finalize_withdrawal_24_guards {TB D : Type _}
    (tbInst : AspisV2Wrap4.local_payment_v2.TraceBuilder24 TB)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (profile release pool_prog master domain : Array Std.U8 32#usize)
    (asset_id : Std.U32) (ckpt_seq : Std.U64)
    (anchor_root nullifier : Array Std.U32 10#usize) (output_lane : Std.U8)
    (in_val amount fee : Std.U32) (fee_payout dest vault : Array Std.U8 32#usize)
    (d_chg_salt chg_salt chg_cm : Array Std.U32 10#usize)
    (input_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24)
    (change_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.OutputNoteWitness24)
    (snapshot : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLiveSnapshot24)
    (change_ct : Array Std.U8 152#usize) (bump_hints : Array Std.U8 4#usize)
    (builder : TB) (digest : D) :
    (chg_salt ≠ d_chg_salt →
      AspisV2Wrap4.local_payment_v2.prepare_finalize_withdrawal_24_with_digest
        tbInst dInst profile release pool_prog master domain asset_id ckpt_seq anchor_root nullifier
        output_lane in_val amount fee fee_payout dest vault d_chg_salt chg_salt chg_cm
        input_w change_w snapshot change_ct bump_hints builder digest =
        .ok (.Err .ChangeSaltMismatch, builder)) ∧
    (chg_salt = d_chg_salt → amount.val ≠ 0 → amount.val ≤ in_val.val → amount.val < 1073741824 →
      change_w.value.val + amount.val + fee.val ≠ in_val.val →
      AspisV2Wrap4.local_payment_v2.prepare_finalize_withdrawal_24_with_digest
        tbInst dInst profile release pool_prog master domain asset_id ckpt_seq anchor_root nullifier
        output_lane in_val amount fee fee_payout dest vault d_chg_salt chg_salt chg_cm
        input_w change_w snapshot change_ct bump_hints builder digest =
        .ok (.Err .ConservationMismatch, builder)) ∧
    (chg_salt = d_chg_salt → amount.val ≠ 0 → amount.val ≤ in_val.val → amount.val < 1073741824 →
      change_w.value.val + amount.val + fee.val = in_val.val →
      ¬ (dest ≠ vault ∧ (fee.val = 0 ∨ dest ≠ fee_payout)) →
      AspisV2Wrap4.local_payment_v2.prepare_finalize_withdrawal_24_with_digest
        tbInst dInst profile release pool_prog master domain asset_id ckpt_seq anchor_root nullifier
        output_lane in_val amount fee fee_payout dest vault d_chg_salt chg_salt chg_cm
        input_w change_w snapshot change_ct bump_hints builder digest =
        .ok (.Err .InvalidDestination, builder)) := by
  have hcast_a : (core.convert.num.FromU64U32.from amount).val = amount.val := by
    change (UScalar.cast .U64 amount).val = amount.val
    apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  have hcast_i : (core.convert.num.FromU64U32.from in_val).val = in_val.val := by
    change (UScalar.cast .U64 in_val).val = in_val.val
    apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    unfold AspisV2Wrap4.local_payment_v2.prepare_finalize_withdrawal_24_with_digest
    rw [check_digest24_eq_iff, bind_ok]
    simp [hne]
  · intro hs ha0 hale halt hcons
    unfold AspisV2Wrap4.local_payment_v2.prepare_finalize_withdrawal_24_with_digest
    rw [check_digest24_eq_iff, bind_ok]
    simp only [hs, decide_true, ite_true, lift, bind_ok, withdrawal_amount_valid_24_iff,
      hcast_a, hcast_i, ha0, hale, halt, ne_eq, not_false_eq_true, and_self,
      conserves_24_iff, hcons, decide_false, Bool.false_eq_true, ite_false]
  · intro hs ha0 hale halt hcons hdest
    unfold AspisV2Wrap4.local_payment_v2.prepare_finalize_withdrawal_24_with_digest
    rw [check_digest24_eq_iff, bind_ok]
    simp only [hs, decide_true, ite_true, lift, bind_ok, withdrawal_amount_valid_24_iff,
      hcast_a, hcast_i, ha0, hale, halt, ne_eq, not_false_eq_true, and_self,
      conserves_24_iff, hcons, destination_valid_24_iff, hdest, decide_false, Bool.false_eq_true, ite_false]

/-- Fail-closed guard spec for `prepare_finalize_transfer_24_with_digest`: any Option D1 change or
    recipient salt mismatch or conservation violation fails closed before calling the trace builder. -/
theorem prepare_finalize_transfer_24_guards {TB D : Type _}
    (tbInst : AspisV2Wrap4.local_payment_v2.TraceBuilder24 TB)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (profile release pool_prog master domain : Array Std.U8 32#usize)
    (asset_id : Std.U32) (ckpt_seq : Std.U64)
    (anchor_root nullifier : Array Std.U32 10#usize) (output_lane : Std.U8)
    (in_val fee : Std.U32) (fee_payout : Array Std.U8 32#usize)
    (d_chg_salt d_rec_salt chg_salt rec_salt rec_cm chg_cm : Array Std.U32 10#usize)
    (input_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24)
    (rec_w change_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.OutputNoteWitness24)
    (snapshot : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLiveSnapshot24)
    (rec_ct : Array Std.U8 1248#usize) (change_ct : Array Std.U8 152#usize)
    (bump_hints : Array Std.U8 4#usize) (builder : TB) (digest : D) :
    (chg_salt ≠ d_chg_salt →
      AspisV2Wrap4.local_payment_v2.prepare_finalize_transfer_24_with_digest
        tbInst dInst profile release pool_prog master domain asset_id ckpt_seq anchor_root nullifier
        output_lane in_val fee fee_payout d_chg_salt d_rec_salt chg_salt rec_salt rec_cm chg_cm
        input_w rec_w change_w snapshot rec_ct change_ct bump_hints builder digest =
        .ok (.Err .ChangeSaltMismatch, builder)) ∧
    (chg_salt = d_chg_salt → rec_salt ≠ d_rec_salt →
      AspisV2Wrap4.local_payment_v2.prepare_finalize_transfer_24_with_digest
        tbInst dInst profile release pool_prog master domain asset_id ckpt_seq anchor_root nullifier
        output_lane in_val fee fee_payout d_chg_salt d_rec_salt chg_salt rec_salt rec_cm chg_cm
        input_w rec_w change_w snapshot rec_ct change_ct bump_hints builder digest =
        .ok (.Err .RecipientSaltMismatch, builder)) ∧
    (chg_salt = d_chg_salt → rec_salt = d_rec_salt →
      rec_w.value.val + change_w.value.val + fee.val ≠ in_val.val →
      AspisV2Wrap4.local_payment_v2.prepare_finalize_transfer_24_with_digest
        tbInst dInst profile release pool_prog master domain asset_id ckpt_seq anchor_root nullifier
        output_lane in_val fee fee_payout d_chg_salt d_rec_salt chg_salt rec_salt rec_cm chg_cm
        input_w rec_w change_w snapshot rec_ct change_ct bump_hints builder digest =
        .ok (.Err .ConservationMismatch, builder)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    unfold AspisV2Wrap4.local_payment_v2.prepare_finalize_transfer_24_with_digest
    rw [check_digest24_eq_iff, bind_ok]; simp [hne]
  · intro hs hne
    unfold AspisV2Wrap4.local_payment_v2.prepare_finalize_transfer_24_with_digest
    rw [check_digest24_eq_iff, bind_ok]
    simp only [hs, decide_true, ite_true, check_digest24_eq_iff, bind_ok, hne, decide_false, Bool.false_eq_true, ite_false]
  · intro hs hr hcons
    unfold AspisV2Wrap4.local_payment_v2.prepare_finalize_transfer_24_with_digest
    rw [check_digest24_eq_iff, bind_ok]
    simp only [hs, decide_true, ite_true, check_digest24_eq_iff, bind_ok, hr,
      conserves_24_iff, hcons, decide_false, Bool.false_eq_true, ite_false]

/-! ## 4. `prove_payment_for_publication_24_with_digest` and `browser_payment_new_24_*` Specs -/

theorem push_slice_loop_spec (src : Slice Std.U8) :
    ∀ k : Nat, ∀ (out : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val + k = src.val.length →
      out.val.length + k ≤ Std.Usize.max →
      ∃ out', AspisV2Wrap4.browser_payment_v2.push_slice_loop out src i = .ok out' ∧
        out'.val = out.val ++ src.val.drop i.val := by
  intro k
  induction k with
  | zero =>
    intro out i hi _
    refine ⟨out, ?_, ?_⟩
    · unfold AspisV2Wrap4.browser_payment_v2.push_slice_loop
      rw [loop.eq_1]
      unfold AspisV2Wrap4.browser_payment_v2.push_slice_loop.body
      have hge : ¬ i < src.len := by change ¬ i.val < src.val.length; omega
      simp [hge]
    · have : src.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [this]
  | succ k ih =>
    intro out i hi hcap
    have hlt : i < src.len := by change i.val < src.val.length; omega
    have hilen : i.val < src.val.length := hlt
    have hidx : Slice.index_usize src i = .ok src.val[i.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hilen]
    have hcond : (decide (out.val.length + 1 ≤ Std.U32.max) ||
        decide (out.val.length + 1 ≤ Std.Usize.max)) = true := by
      simp [show out.val.length + 1 ≤ Std.Usize.max by omega]
    obtain ⟨out1, hpush, hout1⟩ : ∃ out1, alloc.vec.Vec.push out src.val[i.val] = .ok out1 ∧
        out1.val = out.val ++ [src.val[i.val]] := by
      unfold alloc.vec.Vec.push
      simp only [hcond, _root_.dite_true]
      exact ⟨_, rfl, by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.concat_eq_append]⟩
    have hi1_val : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Std.Usize.wrapping_add_val_eq]
      have hsrc := src.len.hBounds
      have hlt_size : i.val + 1 < UScalar.size .Usize := by
        rw [UScalar.size]
        change src.val.length < 2 ^ UScalarTy.Usize.numBits at hsrc
        omega
      exact Nat.mod_eq_of_lt hlt_size
    obtain ⟨out', hrest, hout'⟩ := ih out1 (Std.Usize.wrapping_add i 1#usize)
      (by omega) (by rw [hout1, List.length_append]; simp; omega)
    refine ⟨out', ?_, ?_⟩
    · unfold AspisV2Wrap4.browser_payment_v2.push_slice_loop
      rw [loop.eq_1]
      have hbody_eq :
          AspisV2Wrap4.browser_payment_v2.push_slice_loop.body src out i =
            .ok (ControlFlow.cont (out1, i.wrapping_add 1#usize)) := by
        unfold AspisV2Wrap4.browser_payment_v2.push_slice_loop.body
        simp only [hlt, ite_true, hidx, bind_ok, hpush, lift]
      dsimp only
      rw [hbody_eq, bind_ok]
      exact hrest
    · rw [hout', hout1, hi1_val, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hilen]

theorem push_slice_spec (out : alloc.vec.Vec Std.U8) (src : Slice Std.U8)
    (hcap : out.val.length + src.val.length ≤ Std.Usize.max) :
    ∃ out', AspisV2Wrap4.browser_payment_v2.push_slice out src = .ok out' ∧
      out'.val = out.val ++ src.val := by
  simpa using push_slice_loop_spec src src.val.length out 0#usize (by simp) hcap

theorem wrap4_proof_bytes_eq :
    AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES = .ok 65372#usize := by
  have heq : AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES =
      AspisV2Prover.f5w24_format.PROOF_BYTES := by
    simp only [
      AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES,
      AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY,
      AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY,
      AspisV2.aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_CERTIFICATE,
      AspisV2.aspis_r1_cost_probe.f5w24_format.CERTIFICATE_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_NODES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.NODES_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.SLOT_NODES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OPENINGS_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FINAL,
      AspisV2.aspis_r1_cost_probe.f5w24_format.FINAL_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND1,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT,
      AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_ROOT_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND0,
      AspisV2.aspis_r1_cost_probe.f5w24_format.ROUND_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE,
      AspisV2.aspis_r1_cost_probe.f5w24_format.INACTIVE_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OOD,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OOD_ENDPOINTS_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_SEMANTIC,
      AspisV2.aspis_r1_cost_probe.f5w24_format.SEMANTIC_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.SEMANTIC_PREFIX_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_HEADER,
      AspisV2.aspis_r1_cost_probe.f5w24_format.HEADER_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES,
      AspisV2.aspis_r1_cost_probe.f5w24_format.COLS,
      AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OOD_POINTS,
      AspisV2.aspis_r1_cost_probe.f5w24_format.SEM_ROUND_COEFFS,
      AspisV2.aspis_r1_cost_probe.f5w24_format.FOLD_ROUND_COEFFS,
      AspisV2Prover.f5w24_format.PROOF_BYTES,
      AspisV2Prover.f5w24_format.OFF_GEOMETRY,
      AspisV2Prover.f5w24_format.GEOMETRY_BYTES,
      AspisV2Prover.f5w24_format.OFF_CERTIFICATE,
      AspisV2Prover.f5w24_format.CERTIFICATE_BYTES,
      AspisV2Prover.f5w24_format.OFF_NODES,
      AspisV2Prover.f5w24_format.NODES_BYTES,
      AspisV2Prover.f5w24_format.SLOT_NODES,
      AspisV2Prover.f5w24_format.OFF_OPENINGS,
      AspisV2Prover.f5w24_format.OPENINGS_BYTES,
      AspisV2Prover.f5w24_format.OPENING_BYTES,
      AspisV2Prover.f5w24_format.FOLDED_LEAF_BYTES,
      AspisV2Prover.f5w24_format.C2_LEAF_BYTES,
      AspisV2Prover.f5w24_format.C2_POINT_BYTES,
      AspisV2Prover.f5w24_format.C1_LEAF_BYTES,
      AspisV2Prover.f5w24_format.C1_POINT_BYTES,
      AspisV2Prover.f5w24_format.OFF_FINAL,
      AspisV2Prover.f5w24_format.FINAL_BYTES,
      AspisV2Prover.f5w24_format.OFF_ROUND1,
      AspisV2Prover.f5w24_format.OFF_FOLDED_ROOT,
      AspisV2Prover.f5w24_format.FOLDED_ROOT_BYTES,
      AspisV2Prover.f5w24_format.OFF_ROUND0,
      AspisV2Prover.f5w24_format.ROUND_BYTES,
      AspisV2Prover.f5w24_format.OFF_INACTIVE,
      AspisV2Prover.f5w24_format.INACTIVE_BYTES,
      AspisV2Prover.f5w24_format.OFF_OOD,
      AspisV2Prover.f5w24_format.OOD_ENDPOINTS_BYTES,
      AspisV2Prover.f5w24_format.OFF_SEMANTIC,
      AspisV2Prover.f5w24_format.SEMANTIC_BYTES,
      AspisV2Prover.f5w24_format.SEMANTIC_PREFIX_BYTES,
      AspisV2Prover.f5w24_format.OFF_HEADER,
      AspisV2Prover.f5w24_format.HEADER_BYTES,
      AspisV2Prover.f5w24_format.QUERIES,
      AspisV2Prover.f5w24_format.F_BYTES,
      AspisV2Prover.f5w24_format.G_BYTES,
      AspisV2Prover.f5w24_format.COLS,
      AspisV2Prover.f5w24_format.BASE_COLS,
      AspisV2Prover.f5w24_format.OOD_POINTS,
      AspisV2Prover.f5w24_format.SEM_ROUND_COEFFS,
      AspisV2Prover.f5w24_format.FOLD_ROUND_COEFFS]
  rw [heq, V2.ProverRefine4.fmt_proof_bytes]

theorem prove_payment_for_publication_24_prover_err {P D : Type _}
    (pInst : AspisV2Wrap4.browser_payment_v2.Prover24 P)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) (prover prover1 : P) (digest : D)
    (e : AspisV2Wrap4.aspis_r1_cost_probe.verifier.Error)
    (hprove : pInst.prove prover stmt tr .S2 = .ok (.Err e, prover1)) :
    AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
      pInst dInst req stmt tr hints carrier prover digest =
      .ok (.Err (.Prover e), prover1) := by
  unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
  rw [hprove, bind_ok]
  rfl

theorem prove_payment_for_publication_24_bad_len {P D : Type _}
    (pInst : AspisV2Wrap4.browser_payment_v2.Prover24 P)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) (prover prover1 : P) (digest : D)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (hprove : pInst.prove prover stmt tr .S2 = .ok (.Ok (proof, ranks, attempt), prover1))
    (hlen : proof.val.length ≠ 65372) :
    AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
      pInst dInst req stmt tr hints carrier prover digest =
      .ok (.Err .ProofLength, prover1) := by
  unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
  have hne : (alloc.vec.Vec.len proof != 65372#usize) = true := by
    apply bne_iff_ne.mpr
    intro h; exact hlen (congrArg UScalar.val h)
  rw [hprove, bind_ok]
  change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = _
  rw [wrap4_proof_bytes_eq, bind_ok]
  simp only [hne, ite_true]

theorem prove_payment_for_publication_24_verify_err {P D : Type _}
    (pInst : AspisV2Wrap4.browser_payment_v2.Prover24 P)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) (prover prover1 : P) (digest : D)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (ve : AspisV2Wrap4.aspis_r1_cost_probe.verifier.Error)
    (hprove : pInst.prove prover stmt tr .S2 = .ok (.Ok (proof, ranks, attempt), prover1))
    (hlen : proof.val.length = 65372)
    (hver : AspisV2Wrap4.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
      dInst stmt (alloc.vec.Vec.deref proof) digest = .ok (.Err ve)) :
    AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
      pInst dInst req stmt tr hints carrier prover digest =
      .ok (.Err (.Verify ve), prover1) := by
  unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
  have hlen_eq : alloc.vec.Vec.len proof = 65372#usize := UScalar.eq_of_val_eq hlen
  rw [hprove, bind_ok]
  change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = _
  rw [wrap4_proof_bytes_eq, bind_ok]
  simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hver, bind_ok]

def expectedRelayBody
    (req_bytes : Array Std.U8 429#usize) (after_bytes : Array Std.U8 848#usize)
    (proof_bytes : List Std.U8) (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) : List Std.U8 :=
  let clen : Std.U16 := UScalar.cast .U16 carrier.len
  let lo : Std.U8 := UScalar.cast .U8 clen
  let hi : Std.U8 := UScalar.cast .U8 (Std.U16.wrapping_shr clen 8#u32)
  AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.val ++
    req_bytes.val ++ after_bytes.val ++ proof_bytes ++ hints.val ++ [lo, hi] ++ carrier.val

theorem prove_payment_for_publication_24_ok_spec {P D : Type}
    (pInst : AspisV2Wrap4.browser_payment_v2.Prover24 P)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) (prover prover1 : P) (digest : D)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (req_bytes : Array Std.U8 429#usize) (after_bytes : Array Std.U8 848#usize)
    (hprove : pInst.prove prover stmt tr .S2 = .ok (.Ok (proof, ranks, attempt), prover1))
    (hlen : proof.val.length = 65372)
    (hver : AspisV2Wrap4.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
      dInst stmt (alloc.vec.Vec.deref proof) digest = .ok (.Ok ()))
    (henc : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req =
      .ok (.Ok req_bytes))
    (hafter : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
      stmt.transition.candidate_afterstate = .ok after_bytes)
    (hcar : carrier.val.length ≤ 65535) :
    ∃ pub, AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
      pInst dInst req stmt tr hints carrier prover digest = .ok (.Ok pub, prover1) ∧
      pub.proof_bytes = 65372#usize ∧
      pub.attempt = attempt ∧
      pub.body.val = expectedRelayBody req_bytes after_bytes proof.val hints carrier := by
  unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
  have hlen_eq : alloc.vec.Vec.len proof = 65372#usize := UScalar.eq_of_val_eq hlen
  have hcar_not_gt : ¬ carrier.len > 65535#usize := by
    change ¬ 65535 < carrier.val.length; omega
  have hmax : 132200 ≤ Std.Usize.max :=
    V2.ProverRefine4.usize_max_ge_big 132200 (by decide)
  let initVec := alloc.vec.Vec.with_capacity Std.U8
    (Std.Usize.wrapping_add
      (Std.Usize.wrapping_add
        (Std.Usize.wrapping_add
          (Std.Usize.wrapping_add
            (Std.Usize.wrapping_add
              (Std.Usize.wrapping_add 8#usize (Array.to_slice req_bytes).len)
              (Array.to_slice after_bytes).len)
            65372#usize)
          4#usize)
        2#usize)
      carrier.len)
  have hinit_val : initVec.val = [] := by simp [initVec, alloc.vec.Vec.with_capacity]
  obtain ⟨b1, hb1, hv1⟩ := push_slice_spec initVec
    (Array.to_slice AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC)
    (by simp [hinit_val, Array.to_slice, AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.property]; omega)
  obtain ⟨b2, hb2, hv2⟩ := push_slice_spec b1 (Array.to_slice req_bytes)
    (by simp [hv1, hinit_val, Array.to_slice, AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property]; omega)
  obtain ⟨b3, hb3, hv3⟩ := push_slice_spec b2 (Array.to_slice after_bytes)
    (by simp [hv2, hv1, hinit_val, Array.to_slice, AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property]; omega)
  obtain ⟨b4, hb4, hv4⟩ := push_slice_spec b3 (alloc.vec.Vec.deref proof)
    (by simp [hv3, hv2, hv1, hinit_val, Array.to_slice, alloc.vec.Vec.deref, AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property, hlen]; omega)
  obtain ⟨b5, hb5, hv5⟩ := push_slice_spec b4 (Array.to_slice hints)
    (by simp [hv4, hv3, hv2, hv1, hinit_val, Array.to_slice, alloc.vec.Vec.deref, AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property, hlen, hints.property]; omega)
  let clen : Std.U16 := UScalar.cast .U16 carrier.len
  let clenArr : Array Std.U8 2#usize := Array.make 2#usize
    [UScalar.cast .U8 clen, UScalar.cast .U8 (Std.U16.wrapping_shr clen 8#u32)]
  obtain ⟨b6, hb6, hv6⟩ := push_slice_spec b5 (Array.to_slice clenArr)
    (by simp [hv5, hv4, hv3, hv2, hv1, hinit_val, Array.to_slice, alloc.vec.Vec.deref, AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property, hlen, hints.property, clenArr.property]; omega)
  obtain ⟨b7, hb7, hv7⟩ := push_slice_spec b6 carrier
    (by simp [hv6, hv5, hv4, hv3, hv2, hv1, hinit_val, Array.to_slice, alloc.vec.Vec.deref, AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property, hlen, hints.property, clenArr.property]; omega)
  refine ⟨{ body := b7, proof_bytes := 65372#usize, attempt := attempt }, ?_, rfl, rfl, ?_⟩
  · rw [hprove, bind_ok]
    change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = _
    rw [wrap4_proof_bytes_eq, bind_ok]
    simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hver, bind_ok,
      henc, hafter, hcar_not_gt, lift]
    change (do
      let body1 ← AspisV2Wrap4.browser_payment_v2.push_slice initVec (Array.to_slice AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC)
      let body2 ← AspisV2Wrap4.browser_payment_v2.push_slice body1 (Array.to_slice req_bytes)
      let body3 ← AspisV2Wrap4.browser_payment_v2.push_slice body2 (Array.to_slice after_bytes)
      let body4 ← AspisV2Wrap4.browser_payment_v2.push_slice body3 (alloc.vec.Vec.deref proof)
      let body5 ← AspisV2Wrap4.browser_payment_v2.push_slice body4 (Array.to_slice hints)
      let body6 ← AspisV2Wrap4.browser_payment_v2.push_slice body5 (Array.to_slice clenArr)
      let body7 ← AspisV2Wrap4.browser_payment_v2.push_slice body6 carrier
      ok (core.result.Result.Ok
        ({ body := body7, proof_bytes := 65372#usize, attempt := attempt } :
          AspisV2Wrap4.browser_payment_v2.Publication24), prover1)) = _
    refine (congrArg (fun x => Std.bind x _) hb1).trans ((bind_ok b1 _).trans ?_)
    refine (congrArg (fun x => Std.bind x _) hb2).trans ((bind_ok b2 _).trans ?_)
    refine (congrArg (fun x => Std.bind x _) hb3).trans ((bind_ok b3 _).trans ?_)
    refine (congrArg (fun x => Std.bind x _) hb4).trans ((bind_ok b4 _).trans ?_)
    refine (congrArg (fun x => Std.bind x _) hb5).trans ((bind_ok b5 _).trans ?_)
    refine (congrArg (fun x => Std.bind x _) hb6).trans ((bind_ok b6 _).trans ?_)
    refine (congrArg (fun x => Std.bind x _) hb7).trans ((bind_ok b7 _).trans rfl)
  · simp only [hv7, hv6, hv5, hv4, hv3, hv2, hv1, hinit_val, List.nil_append, Array.to_slice,
      alloc.vec.Vec.deref, Slice.from_val, Array.from_val, clenArr, Array.make,
      expectedRelayBody, clen, List.append_assoc]

theorem proof_of_expectedRelayBody
    (req_bytes : Array Std.U8 429#usize) (after_bytes : Array Std.U8 848#usize)
    (proof_bytes : List Std.U8) (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (hlen : proof_bytes.length = 65372) :
    ((expectedRelayBody req_bytes after_bytes proof_bytes hints carrier).drop 1285).take 65372 =
      proof_bytes := by
  have hpre : (AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.val ++ req_bytes.val ++ after_bytes.val).length = 1285 := by
    simp [AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property]
  let clen : Std.U16 := UScalar.cast .U16 carrier.len
  let lo : Std.U8 := UScalar.cast .U8 clen
  let hi : Std.U8 := UScalar.cast .U8 (Std.U16.wrapping_shr clen 8#u32)
  have h1 :
      expectedRelayBody req_bytes after_bytes proof_bytes hints carrier =
      (AspisV2Wrap4.browser_payment_v2.V2_RELAY_MAGIC.val ++ req_bytes.val ++ after_bytes.val) ++
        (proof_bytes ++ (hints.val ++ [lo, hi] ++ carrier.val)) := by
    simp [expectedRelayBody, clen, lo, hi, List.append_assoc]
  rw [h1, List.drop_left' hpre, List.take_left' hlen]

/-- Reduction of `browser_payment_new_24_with_digest` on preparation error. -/
theorem browser_payment_new_24_prep_err {Prep P D : Type _}
    (prepInst : AspisV2Wrap4.browser_payment_v2.PaymentPreparer24 Prep)
    (pInst : AspisV2Wrap4.browser_payment_v2.Prover24 P)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (preparer preparer1 : Prep) (prover : P) (digest : D)
    (e : AspisV2Wrap4.local_payment_v2.PrepareCoreError24)
    (hprep : prepInst.prepare preparer = .ok (.Err e, preparer1)) :
    AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_digest
      prepInst pInst dInst preparer prover digest =
      .ok (.Err (.Prepare e), preparer1, prover) := by
  unfold AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_digest
  simp only [hprep, bind_ok]
  rfl

/-- Reduction of `browser_payment_new_24_with_digest` on successful preparation. -/
theorem browser_payment_new_24_prep_ok {Prep P D : Type _}
    (prepInst : AspisV2Wrap4.browser_payment_v2.PaymentPreparer24 Prep)
    (pInst : AspisV2Wrap4.browser_payment_v2.Prover24 P)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (preparer preparer1 : Prep) (prover : P) (digest : D)
    (p : AspisV2Wrap4.local_payment_v2.PreparedCore24)
    (hprep : prepInst.prepare preparer = .ok (.Ok p, preparer1)) :
    AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_digest
      prepInst pInst dInst preparer prover digest =
      (do
        let (r1, prover1) ←
          AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
            pInst dInst p.request p.statement p.trace p.bump_hints
            (alloc.vec.Vec.deref p.carrier) prover digest
        match r1 with
        | .Ok pub_ =>
          ok (.Ok { request := p.request, body := pub_.body, proof_bytes := pub_.proof_bytes,
                    attempt := pub_.attempt }, preparer1, prover1)
        | .Err e => ok (.Err (.Publish e), preparer1, prover1)) := by
  unfold AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_digest
  simp only [hprep, bind_ok]
  rfl

theorem client_wallet_driver_non_s2
    (pub : AspisV2Client.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Client.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (variant : AspisV2Client.transport.Variant)
    (master : Array Std.U8 32#usize)
    (hne : variant ≠ .S2) :
    AspisV2Client.f5w24_prover.wallet_driver.prove_f5w24_with_master_seed pub tr variant master =
      .ok (.Err .Semantic) := by
  unfold AspisV2Client.f5w24_prover.wallet_driver.prove_f5w24_with_master_seed
  cases variant with
  | S2 => exact False.elim (hne rfl)
  | S1 =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      AspisV2Client.transport.Variant.Insts.CoreCmpPartialEqVariant.eq,
      AspisV2Client.transport.Variant.read_discriminant]
  | D =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      AspisV2Client.transport.Variant.Insts.CoreCmpPartialEqVariant.eq,
      AspisV2Client.transport.Variant.read_discriminant]

/-! ## 11. Extended Wrap4 Glue Specifications (`Bridge24`, `CanonicalTraceBuilderCore24`, `prepare_24`, `NonceProverBackendCore24`, `aspisSweep`, `browser_payment_execute_24`) -/

/-- `decode_owned_response_24` enforces non-null, owner match, and `data.len ≤ 1_000_000` fail-closed. -/
theorem decode_owned_response_24_spec
    (resp : AspisV2Wrap4.local_payment_v2.RpcOwnedAccountResponse24) :
    AspisV2Wrap4.local_payment_v2.decode_owned_response_24 resp =
      if resp.is_null then .ok (.Err .NotFound)
      else if !resp.owner_matches then .ok (.Err .OwnerMismatch)
      else if resp.data.val.length > 1000000 then .ok (.Err .DataTooLarge)
      else .ok (.Ok resp.data) := by
  unfold AspisV2Wrap4.local_payment_v2.decode_owned_response_24
  dsimp only
  rw [validate_owned_account_24_spec]
  by_cases h1 : resp.is_null
  · simp [h1, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  · by_cases h2 : resp.owner_matches
    · by_cases h3 : resp.data.val.length > 1000000
      · simp [h1, h2, h3, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · simp [h1, h2, h3, core.result.Result.Insts.CoreOpsTry.branch]
    · simp [h1, h2, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

/-- `bridge_read_owned_24` propagates transport errors and validates successful responses via
    `decode_owned_response_24`. -/
theorem bridge_read_owned_24_ok_spec {T : Type _}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (transport transport1 : T) (slot : Std.Usize)
    (resp : AspisV2Wrap4.local_payment_v2.RpcOwnedAccountResponse24)
    (hfetch : tInst.fetch_owned_account transport slot = .ok (.Ok resp, transport1)) :
    AspisV2Wrap4.local_payment_v2.bridge_read_owned_24 tInst transport slot =
      (do
        let r1 ← AspisV2Wrap4.local_payment_v2.decode_owned_response_24 resp
        ok (r1, transport1)) := by
  unfold AspisV2Wrap4.local_payment_v2.bridge_read_owned_24
  simp [hfetch, core.result.Result.Insts.CoreOpsTry.branch]

theorem bridge_read_owned_24_err_spec {T : Type _}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (transport transport1 : T) (slot : Std.Usize)
    (e : AspisV2Wrap4.local_payment_v2.BridgeValidationError24)
    (hfetch : tInst.fetch_owned_account transport slot = .ok (.Err e, transport1)) :
    AspisV2Wrap4.local_payment_v2.bridge_read_owned_24 tInst transport slot =
      .ok (.Err e, transport1) := by
  unfold AspisV2Wrap4.local_payment_v2.bridge_read_owned_24
  simp [hfetch, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- `bridge_select_lane_from_8_24` rejects any `output_lane ≥ 8` before invoking transport. -/
theorem bridge_select_lane_from_8_24_bad_lane {T : Type _}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (transport : T) (output_lane : Std.U8) (hge : output_lane.val ≥ 8) :
    AspisV2Wrap4.local_payment_v2.bridge_select_lane_from_8_24 tInst transport output_lane =
      .ok (.Err .LengthMismatch, transport) := by
  unfold AspisV2Wrap4.local_payment_v2.bridge_select_lane_from_8_24
  have hcond : output_lane ≥ 8#u8 := hge
  simp [hcond]

/-- `bridge_select_lane_from_8_24` ALWAYS queries `fetch_lanes_batch` with the fixed
    8-lane order `[0, 1, 2, 3, 4, 5, 6, 7]` regardless of `output_lane < 8`, and rejects
    batches whose length is not 8 (Defect D6). -/
theorem bridge_select_lane_from_8_24_wrong_len {T : Type _}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (transport transport1 : T) (output_lane : Std.U8) (hlt : output_lane.val < 8)
    (vals : alloc.vec.Vec AspisV2Wrap4.local_payment_v2.RpcOwnedAccountResponse24)
    (hfetch : tInst.fetch_lanes_batch transport
      (Array.make 8#usize [0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8]) =
      .ok (.Ok vals, transport1))
    (hne : vals.val.length ≠ 8) :
    AspisV2Wrap4.local_payment_v2.bridge_select_lane_from_8_24 tInst transport output_lane =
      .ok (.Err .LengthMismatch, transport1) := by
  unfold AspisV2Wrap4.local_payment_v2.bridge_select_lane_from_8_24
  have hcond : ¬ (output_lane ≥ 8#u8) := by
    intro h; change output_lane.val ≥ (8#u8).val at h; simp at h; omega
  have hlen : vals.len ≠ 8#usize := by
    intro h
    apply hne
    have hv := congrArg UScalar.val h
    simpa [alloc.vec.Vec.len] using hv
  simp [hcond, fixed_8_lane_order_24_spec, hfetch,
    core.result.Result.Insts.CoreOpsTry.branch,
    validate_multiple_accounts_len_24_spec, hlen,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- `bridge_reserve_nonce_24` is fail-closed: it returns `true` if and only if
    `reserve_nonce_call` returns `.Ok true`, and `false` on both `.Ok false` and `.Err ()`. -/
theorem bridge_reserve_nonce_24_ok_spec {T : Type _}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (transport transport1 : T) (statement nonce : Array Std.U8 32#usize) (v : Bool)
    (hcall : tInst.reserve_nonce_call transport statement nonce = .ok (.Ok v, transport1)) :
    AspisV2Wrap4.local_payment_v2.bridge_reserve_nonce_24 tInst transport statement nonce =
      .ok (v, transport1) := by
  unfold AspisV2Wrap4.local_payment_v2.bridge_reserve_nonce_24
  simp [hcall, reserve_nonce_accepted_24_spec]

theorem bridge_reserve_nonce_24_err_spec {T : Type _}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (transport transport1 : T) (statement nonce : Array Std.U8 32#usize)
    (hcall : tInst.reserve_nonce_call transport statement nonce = .ok (.Err (), transport1)) :
    AspisV2Wrap4.local_payment_v2.bridge_reserve_nonce_24 tInst transport statement nonce =
      .ok (false, transport1) := by
  unfold AspisV2Wrap4.local_payment_v2.bridge_reserve_nonce_24
  simp [hcall, reserve_nonce_accepted_24_spec]

/-- `check_m31_canonical_24` accepts iff `word.val < P` (`2^31 - 1`). -/
theorem check_m31_canonical_24_spec (word : AspisV2Wrap4.aspis_core.field.M31) :
    AspisV2Wrap4.local_payment_v2.check_m31_canonical_24 word =
      if word.val ≥ 2147483647 then .ok (.Err .NonCanonicalField) else .ok (.Ok ()) := by
  unfold AspisV2Wrap4.local_payment_v2.check_m31_canonical_24 AspisV2Wrap4.aspis_core.field.P
  by_cases h : word.val ≥ 2147483647
  · have hc : word ≥ 2147483647#u32 := h
    simp [h, hc]
  · have hc : ¬ (word ≥ 2147483647#u32) := h
    simp [h, hc]

/-- `check_output_lane_matches_24` accepts iff `pair_forest_output_lane_24` derives `l = output_lane`. -/
theorem check_output_lane_matches_24_ok_spec
    (nullifier : Array AspisV2Wrap4.aspis_core.field.M31 10#usize)
    (output_lane l : Std.U8)
    (hder : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.pair_forest_output_lane_24 nullifier =
      .ok (.Ok l)) :
    AspisV2Wrap4.local_payment_v2.check_output_lane_matches_24 nullifier output_lane =
      if output_lane ≠ l then .ok (.Err .OutputLaneMismatch) else .ok (.Ok ()) := by
  unfold AspisV2Wrap4.local_payment_v2.check_output_lane_matches_24
  simp only [hder, bind_ok]
  by_cases h : output_lane = l
  · simp [h]
  · simp [h]

/-- `CanonicalTraceBuilderCore24::build_withdrawal` fails closed with `InvalidStatement` or
    `NonCanonicalTrace` whenever post-build statement validation or trace canonicality fails,
    and succeeds only when all five pre-build guards plus both post-build checks pass. -/
theorem canonical_trace_builder_withdrawal_ok_spec {R : Type _}
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (self : AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R)
    (pub_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.WithdrawalPublic24)
    (input_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24)
    (change_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.OutputNoteWitness24)
    (snapshot : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLiveSnapshot24)
    (output_lane : Std.U8) (ckpt_seq : Std.U64)
    (raw1 : R) (trace : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (h1 : AspisV2Wrap4.local_payment_v2.check_withdrawal_public_canonical_24 pub_w = .ok (.Ok ()))
    (h2 : AspisV2Wrap4.local_payment_v2.check_input_witness_canonical_24 input_w = .ok (.Ok ()))
    (h3 : AspisV2Wrap4.local_payment_v2.check_output_witness_canonical_24 change_w = .ok (.Ok ()))
    (h4 : AspisV2Wrap4.local_payment_v2.check_snapshot_canonical_24 snapshot = .ok (.Ok ()))
    (h5 : AspisV2Wrap4.local_payment_v2.check_output_lane_matches_24 pub_w.nullifier output_lane = .ok (.Ok ()))
    (hraw : rInst.build_withdrawal_raw self.raw pub_w input_w change_w snapshot output_lane ckpt_seq =
      .ok (.Ok (trace, stmt), raw1))
    (hval : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.validate stmt =
      .ok (.Ok ()))
    (htr : rInst.check_trace_canonical raw1 trace = .ok true) :
    (AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24.Insts.V2_browser_walletLocal_payment_v2TraceBuilder24 rInst).build_withdrawal
      self pub_w input_w change_w snapshot output_lane ckpt_seq =
      .ok (.Ok (trace, stmt), { self with raw := raw1 }) := by
  change AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24.Insts.V2_browser_walletLocal_payment_v2TraceBuilder24.build_withdrawal
    rInst self pub_w input_w change_w snapshot output_lane ckpt_seq = _
  unfold AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24.Insts.V2_browser_walletLocal_payment_v2TraceBuilder24.build_withdrawal
  simp [h1, h2, h3, h4, h5, hraw, hval, htr, AspisV2Wrap4.core.result.Result.is_err]

/-- `CanonicalTraceBuilderCore24::build_withdrawal` fails closed on non-canonical trace cells. -/
theorem canonical_trace_builder_withdrawal_noncanonical_trace {R : Type _}
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (self : AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R)
    (pub_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.WithdrawalPublic24)
    (input_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24)
    (change_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.OutputNoteWitness24)
    (snapshot : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLiveSnapshot24)
    (output_lane : Std.U8) (ckpt_seq : Std.U64)
    (raw1 : R) (trace : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (h1 : AspisV2Wrap4.local_payment_v2.check_withdrawal_public_canonical_24 pub_w = .ok (.Ok ()))
    (h2 : AspisV2Wrap4.local_payment_v2.check_input_witness_canonical_24 input_w = .ok (.Ok ()))
    (h3 : AspisV2Wrap4.local_payment_v2.check_output_witness_canonical_24 change_w = .ok (.Ok ()))
    (h4 : AspisV2Wrap4.local_payment_v2.check_snapshot_canonical_24 snapshot = .ok (.Ok ()))
    (h5 : AspisV2Wrap4.local_payment_v2.check_output_lane_matches_24 pub_w.nullifier output_lane = .ok (.Ok ()))
    (hraw : rInst.build_withdrawal_raw self.raw pub_w input_w change_w snapshot output_lane ckpt_seq =
      .ok (.Ok (trace, stmt), raw1))
    (hval : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.validate stmt =
      .ok (.Ok ()))
    (htr : rInst.check_trace_canonical raw1 trace = .ok false) :
    (AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24.Insts.V2_browser_walletLocal_payment_v2TraceBuilder24 rInst).build_withdrawal
      self pub_w input_w change_w snapshot output_lane ckpt_seq =
      .ok (.Err (), { raw := raw1, last_error := some .NonCanonicalTrace }) := by
  change AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24.Insts.V2_browser_walletLocal_payment_v2TraceBuilder24.build_withdrawal
    rInst self pub_w input_w change_w snapshot output_lane ckpt_seq = _
  unfold AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24.Insts.V2_browser_walletLocal_payment_v2TraceBuilder24.build_withdrawal
  simp [h1, h2, h3, h4, h5, hraw, hval, htr, AspisV2Wrap4.core.result.Result.is_err]

/-- `CanonicalTraceBuilderCore24::build_transfer` accepts only when all six pre-build guards
    and both post-build checks pass. -/
theorem canonical_trace_builder_transfer_ok_spec {R : Type _}
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (self : AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R)
    (pub_t : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PrivateTransferPublic24)
    (input_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24)
    (rec_w change_w : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.OutputNoteWitness24)
    (snapshot : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLiveSnapshot24)
    (output_lane : Std.U8) (ckpt_seq : Std.U64)
    (raw1 : R) (trace : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (h1 : AspisV2Wrap4.local_payment_v2.check_transfer_public_canonical_24 pub_t = .ok (.Ok ()))
    (h2 : AspisV2Wrap4.local_payment_v2.check_input_witness_canonical_24 input_w = .ok (.Ok ()))
    (h3 : AspisV2Wrap4.local_payment_v2.check_output_witness_canonical_24 rec_w = .ok (.Ok ()))
    (h4 : AspisV2Wrap4.local_payment_v2.check_output_witness_canonical_24 change_w = .ok (.Ok ()))
    (h5 : AspisV2Wrap4.local_payment_v2.check_snapshot_canonical_24 snapshot = .ok (.Ok ()))
    (h6 : AspisV2Wrap4.local_payment_v2.check_output_lane_matches_24 pub_t.nullifier output_lane = .ok (.Ok ()))
    (hraw : rInst.build_transfer_raw self.raw pub_t input_w rec_w change_w snapshot output_lane ckpt_seq =
      .ok (.Ok (trace, stmt), raw1))
    (hval : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.validate stmt =
      .ok (.Ok ()))
    (htr : rInst.check_trace_canonical raw1 trace = .ok true) :
    (AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24.Insts.V2_browser_walletLocal_payment_v2TraceBuilder24 rInst).build_transfer
      self pub_t input_w rec_w change_w snapshot output_lane ckpt_seq =
      .ok (.Ok (trace, stmt), { self with raw := raw1 }) := by
  change AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24.Insts.V2_browser_walletLocal_payment_v2TraceBuilder24.build_transfer
    rInst self pub_t input_w rec_w change_w snapshot output_lane ckpt_seq = _
  unfold AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24.Insts.V2_browser_walletLocal_payment_v2TraceBuilder24.build_transfer
  simp [h1, h2, h3, h4, h5, h6, hraw, hval, htr, AspisV2Wrap4.core.result.Result.is_err]

/-- `prepare_payment_core_24_with_digest` fails closed on key/owner mismatch before any RPC call. -/
theorem prepare_payment_core_24_owner_mismatch {T H R D : Type _}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (input : AspisV2Wrap4.local_payment_v2.PrepareInput24)
    (live_leaves anchor_leaves : Array (alloc.vec.Vec
      AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLeafWitness24) 8#usize)
    (transport : T) (host : H)
    (tb : AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R) (digest : D)
    (hmis : AspisV2Wrap4.aspis_r1_cost_probe.f5w24_prover.client_wallet.owner_matches
      input.nk input.owner = .ok false) :
    AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
      tInst hInst rInst dInst input live_leaves anchor_leaves transport host tb digest =
      .ok (.Err .OwnerKeyMismatch, transport, host, tb) := by
  unfold AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
  simp [hmis]

/-- `prepare_payment_core_24_with_digest` fails closed when the input note is absent from `anchor_leaves`. -/
theorem prepare_payment_core_24_input_not_found {T H R D : Type _}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (input : AspisV2Wrap4.local_payment_v2.PrepareInput24)
    (live_leaves anchor_leaves : Array (alloc.vec.Vec
      AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLeafWitness24) 8#usize)
    (transport : T) (host : H)
    (tb : AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R) (digest : D)
    (hok : AspisV2Wrap4.aspis_r1_cost_probe.f5w24_prover.client_wallet.owner_matches
      input.nk input.owner = .ok true)
    (hloc : AspisV2Wrap4.aspis_r1_cost_probe.f5w24_prover.client_wallet.locate
      anchor_leaves input.owner input.in_val input.asset_id input.in_salt = .ok none) :
    AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
      tInst hInst rInst dInst input live_leaves anchor_leaves transport host tb digest =
      .ok (.Err .InputNotFound, transport, host, tb) := by
  unfold AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
  simp [hok, hloc]

/-- `sweep_phase_dispatch_24` rejects any phase outside `{1, 2, 3}` with `Error.Semantic`
    without calling `SweepHost24`. -/
theorem sweep_phase_dispatch_24_bad_phase {S : Type _}
    (sInst : AspisV2Wrap4.browser_payment_v2.SweepHost24 S)
    (host : S) (phase : Std.U8) (packed salt : Slice Std.U8)
    (hbad : phase.val < 1 ∨ phase.val > 3) :
    AspisV2Wrap4.browser_payment_v2.sweep_phase_dispatch_24 sInst host phase packed salt =
      .ok (.Err .Semantic, host) := by
  unfold AspisV2Wrap4.browser_payment_v2.sweep_phase_dispatch_24
  rcases hbad with hlt | hgt
  · have hc : phase < 1#u8 := hlt
    simp [hc]
  · have hc1 : ¬ (phase < 1#u8) := by
      intro h; change phase.val < (1#u8).val at h; simp at h; omega
    have hc2 : phase > 3#u8 := hgt
    simp [hc1, hc2]

/-- `sweep_phase_dispatch_24` forwards phases `1`, `2`, `3` directly to `sweep_with_host_24`. -/
theorem sweep_phase_dispatch_24_valid_phase {S : Type _}
    (sInst : AspisV2Wrap4.browser_payment_v2.SweepHost24 S)
    (host : S) (phase : Std.U8) (packed salt : Slice Std.U8)
    (hlo : 1 ≤ phase.val) (hhi : phase.val ≤ 3) :
    AspisV2Wrap4.browser_payment_v2.sweep_phase_dispatch_24 sInst host phase packed salt =
      AspisV2Wrap4.browser_payment_v2.sweep_with_host_24 sInst host phase packed salt := by
  unfold AspisV2Wrap4.browser_payment_v2.sweep_phase_dispatch_24
  have hc1 : ¬ (phase < 1#u8) := by
    intro h; change phase.val < (1#u8).val at h; simp at h; omega
  have hc2 : ¬ (phase > 3#u8) := by
    intro h; change phase.val > (3#u8).val at h; simp at h; omega
  simp [hc1, hc2]

/-- `NonceProverBackendCore24::prove_with_mode` dispatches `Sequential` to `prove_sequential`
    and `Parallel` to `prove_parallel` with `sweep_host`. -/
theorem nonce_prover_backend_core_24_seq_spec {N S : Type _}
    (nInst : AspisV2Wrap4.browser_payment_v2.NonceStoreDriver24 N)
    (sInst : AspisV2Wrap4.browser_payment_v2.SweepHost24 S)
    (self : AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24 N S)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (variant : AspisV2Wrap4.aspis_r1_cost_probe.transport.Variant) :
    (AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24.Insts.V2_browser_walletBrowser_payment_v2NonceProverBackend24
      nInst sInst).prove_with_mode self stmt tr variant .Sequential =
      (do
        let (r, driver1) ← nInst.prove_sequential self.driver stmt tr variant
        ok (r, { self with driver := driver1 })) := by
  rfl

theorem nonce_prover_backend_core_24_par_spec {N S : Type _}
    (nInst : AspisV2Wrap4.browser_payment_v2.NonceStoreDriver24 N)
    (sInst : AspisV2Wrap4.browser_payment_v2.SweepHost24 S)
    (self : AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24 N S)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (variant : AspisV2Wrap4.aspis_r1_cost_probe.transport.Variant) :
    (AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24.Insts.V2_browser_walletBrowser_payment_v2NonceProverBackend24
      nInst sInst).prove_with_mode self stmt tr variant .Parallel =
      (do
        let (r, driver1, sh1) ← nInst.prove_parallel sInst self.driver stmt tr variant self.sweep_host
        ok (r, { driver := driver1, sweep_host := sh1 })) := by
  rfl

/-- `ReadyPreparer24::prepare` consumes its prepared payload once and fails closed (`ExternalIo`) if empty. -/
theorem ready_preparer_24_some_spec
    (r : core.result.Result AspisV2Wrap4.local_payment_v2.PreparedCore24
      AspisV2Wrap4.local_payment_v2.PrepareCoreError24) :
    AspisV2Wrap4.browser_payment_v2.ReadyPreparer24.Insts.V2_browser_walletBrowser_payment_v2PaymentPreparer24.prepare
      { prepared := some r } = .ok (r, { prepared := none }) := by
  rfl

theorem ready_preparer_24_none_spec :
    AspisV2Wrap4.browser_payment_v2.ReadyPreparer24.Insts.V2_browser_walletBrowser_payment_v2PaymentPreparer24.prepare
      { prepared := none } = .ok (.Err .ExternalIo, { prepared := none }) := by
  rfl

/-- Reduction of the outermost translated entry `browser_payment_execute_24_with_mode`
    when `prepare_payment_core_24_with_digest` fails: fails closed with `Prepare e`
    without ever calling the prover. -/
theorem browser_payment_execute_24_prep_err {T H R N S D : Type _}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (nInst : AspisV2Wrap4.browser_payment_v2.NonceStoreDriver24 N)
    (sInst : AspisV2Wrap4.browser_payment_v2.SweepHost24 S)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (input : AspisV2Wrap4.local_payment_v2.PrepareInput24)
    (live_leaves anchor_leaves : Array (alloc.vec.Vec
      AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLeafWitness24) 8#usize)
    (transport transport1 : T) (host host1 : H)
    (tb tb1 : AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R)
    (parallel : Bool) (driver : N) (sweep_host : S) (digest : D)
    (e : AspisV2Wrap4.local_payment_v2.PrepareCoreError24)
    (hprep : AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
      tInst hInst rInst dInst input live_leaves anchor_leaves transport host tb digest =
      .ok (.Err e, transport1, host1, tb1)) :
    AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_with_mode
      tInst hInst rInst nInst sInst dInst input live_leaves anchor_leaves
      transport host tb parallel driver sweep_host digest =
      .ok (.Err (.Prepare e), transport1, host1, tb1) := by
  unfold AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_with_mode
  have hnew :
      AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_mode
        AspisV2Wrap4.browser_payment_v2.ReadyPreparer24.Insts.V2_browser_walletBrowser_payment_v2PaymentPreparer24
        (AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24.Insts.V2_browser_walletBrowser_payment_v2NonceProverBackend24
          nInst sInst)
        dInst { prepared := some (.Err e) } parallel { driver, sweep_host } digest =
        .ok (.Err (.Prepare e), { prepared := none }) := by
    unfold AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_mode
    rw [browser_payment_new_24_prep_err
      AspisV2Wrap4.browser_payment_v2.ReadyPreparer24.Insts.V2_browser_walletBrowser_payment_v2PaymentPreparer24
      _ dInst { prepared := some (.Err e) } { prepared := none } _ digest e rfl]
    simp [bind_ok]
  simp [hprep, hnew]

/-- Reduction of the outermost translated entry `browser_payment_execute_24_with_mode`
    when `prepare_payment_core_24_with_digest` succeeds: passes the prepared core directly
    into `browser_payment_new_24_with_mode` backed by `NonceProverBackendCore24`. -/
theorem browser_payment_execute_24_prep_ok {T H R N S D : Type _}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (nInst : AspisV2Wrap4.browser_payment_v2.NonceStoreDriver24 N)
    (sInst : AspisV2Wrap4.browser_payment_v2.SweepHost24 S)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 D)
    (input : AspisV2Wrap4.local_payment_v2.PrepareInput24)
    (live_leaves anchor_leaves : Array (alloc.vec.Vec
      AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLeafWitness24) 8#usize)
    (transport transport1 : T) (host host1 : H)
    (tb tb1 : AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R)
    (parallel : Bool) (driver : N) (sweep_host : S) (digest : D)
    (p : AspisV2Wrap4.local_payment_v2.PreparedCore24)
    (hprep : AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
      tInst hInst rInst dInst input live_leaves anchor_leaves transport host tb digest =
      .ok (.Ok p, transport1, host1, tb1)) :
    AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_with_mode
      tInst hInst rInst nInst sInst dInst input live_leaves anchor_leaves
      transport host tb parallel driver sweep_host digest =
      (do
        let (r, _) ←
          AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_mode
            AspisV2Wrap4.browser_payment_v2.ReadyPreparer24.Insts.V2_browser_walletBrowser_payment_v2PaymentPreparer24
            (AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24.Insts.V2_browser_walletBrowser_payment_v2NonceProverBackend24
              nInst sInst)
            dInst { prepared := some (.Ok p) } parallel { driver, sweep_host } digest
        ok (r, transport1, host1, tb1)) := by
  unfold AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_with_mode
  simp only [hprep, bind_ok]
  rfl

end V2.Wrap4
