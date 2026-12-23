import AspisV2Wrap2.Funs
import AspisV2.Funs
import AspisV2Prover.Funs
import AspisV2Client.Funs
import Calculations
import Nonce
import Layout14

/-!
# Wrap2Step3 — Discharging All Eight `AspisV2Wrap` External Axioms & Pure Wrapper Specs

Targets the `V2-PIN-5R6` client-only emission `AspisV2Wrap2` (zero new axioms in
`TypesExternal.lean` and `FunsExternal.lean`, wired directly to pinned `V2-PIN-5`
`AspisV2` `323ccaad` and `AspisV2Prover` `6dd16b61`) alongside `AspisV2Client` (`dd53cea7`).

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section
namespace V2.Wrap2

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

/-! ## 1. Step 3A: Discharging all seven Poseidon2-24 external axioms -/

theorem wrap2_permute24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.permute24 =
      AspisV2Client.aspis_statement.poseidon24.permute24 := by
  with_unfolding_all rfl

theorem wrap2_pair_leaf_compress_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.pair_leaf_compress_24 =
      AspisV2Client.aspis_statement.poseidon24.pair_leaf_compress_24 := by
  with_unfolding_all rfl

theorem wrap2_merkle_node_compress_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.merkle_node_compress_24 =
      AspisV2Client.aspis_statement.poseidon24.merkle_node_compress_24 := by
  with_unfolding_all rfl

theorem wrap2_hash_fields_state_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.hash_fields_state_24 =
      AspisV2Client.aspis_statement.poseidon24.hash_fields_state_24 := by
  with_unfolding_all rfl

theorem wrap2_hash_fields_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.hash_fields_24 =
      AspisV2Client.aspis_statement.poseidon24.hash_fields_24 := by
  with_unfolding_all rfl

theorem wrap2_derive_owner_key_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.derive_owner_key_24 =
      AspisV2Client.aspis_statement.poseidon24.derive_owner_key_24 := by
  with_unfolding_all rfl

theorem wrap2_derive_nullifier_state_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.derive_nullifier_state_24 =
      AspisV2Client.aspis_statement.poseidon24.derive_nullifier_state_24 := by
  with_unfolding_all rfl

theorem wrap2_derive_nullifier_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.derive_nullifier_24 =
      AspisV2Client.aspis_statement.poseidon24.derive_nullifier_24 := by
  with_unfolding_all rfl

theorem wrap2_derive_output_salts_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.derive_output_salts_24 =
      AspisV2Client.aspis_statement.poseidon24.derive_output_salts_24 := by
  with_unfolding_all rfl

theorem wrap2_is_valid_deposit_position_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.is_valid_deposit_position_24 =
      AspisV2Client.aspis_statement.poseidon24.is_valid_deposit_position_24 := by
  with_unfolding_all rfl

theorem wrap2_derive_deposit_salt_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.derive_deposit_salt_24 =
      AspisV2Client.aspis_statement.poseidon24.derive_deposit_salt_24 := by
  with_unfolding_all rfl

theorem wrap2_note_commitment_24_eq_client :
    AspisV2Wrap2.aspis_statement.poseidon24.note_commitment_24 =
      AspisV2Client.aspis_statement.poseidon24.note_commitment_24 := by
  with_unfolding_all rfl

/-- Axiom 1 discharged: `AspisV2Wrap2.pair_leaf_compress_24` matches the pinned Pool Option B3 pair-leaf compression. -/
theorem wrap2_pair_leaf_compress_24_spec (a b : Array U32 10#usize) (occ : Bool) :
    AspisV2Wrap2.aspis_statement.poseidon24.pair_leaf_compress_24 a b occ =
      AspisV2Pool.pair_forest_w24.pair_leaf_compress_24_pool a b occ := by
  rw [wrap2_pair_leaf_compress_24_eq_client]
  exact V2.ClientProof.pair a b occ

/-- Axiom 2 discharged: `AspisV2Wrap2.derive_owner_key_24` matches Poseidon2-24 sponge under `DOMAIN_OWNER_KEY`. -/
theorem wrap2_derive_owner_key_24_spec (k : Array U32 10#usize) (hk : Clean k.val) :
    ∃ v, AspisV2Wrap2.aspis_statement.poseidon24.derive_owner_key_24 k = .ok v ∧
      DigestCanonical v ∧
      digest24OfArray v = digestOfState24 (sponge 0x41530001 k.val) := by
  rw [wrap2_derive_owner_key_24_eq_client]
  exact V2.ClientProof.owner k hk

/-- Axiom 3 discharged: `AspisV2Wrap2.derive_nullifier_24` matches Poseidon2-24 sponge under `DOMAIN_NULLIFIER`. -/
theorem wrap2_derive_nullifier_24_spec (k s : Array U32 10#usize) (hk : Clean k.val) (hs : Clean s.val) :
    ∃ v, AspisV2Wrap2.aspis_statement.poseidon24.derive_nullifier_24 k s = .ok v ∧
      DigestCanonical v ∧
      digest24OfArray v = digestOfState24 (sponge 0x41530002 (k.val ++ s.val)) := by
  rw [wrap2_derive_nullifier_24_eq_client]
  obtain ⟨t, ht, ct, et⟩ := V2.ClientProof.nullifierState k s hk hs
  obtain ⟨v, hv, ev, cv⟩ := V2.ClientProof.firstTen_spec t
  refine ⟨v, ?_, cv ct, by rw [ev, et]; rfl⟩
  rw [AspisV2Client.aspis_statement.poseidon24.derive_nullifier_24, ht, bind_ok]
  exact hv

/-- Axiom 4 discharged: `AspisV2Wrap2.derive_output_salts_24` matches Option D1 parallel domain-separated squeezes. -/
theorem wrap2_derive_output_salts_24_spec (k s : Array U32 10#usize) (hk : Clean k.val) (hs : Clean s.val) :
    ∃ c r, AspisV2Wrap2.aspis_statement.poseidon24.derive_output_salts_24 k s = .ok (c, r) ∧
      DigestCanonical c ∧ DigestCanonical r ∧
      digest24OfArray c = squeeze (nf k s) 0x41530007 ∧
      digest24OfArray r = squeeze (nf k s) 0x41530008 := by
  rw [wrap2_derive_output_salts_24_eq_client]
  simpa only [AspisV2Client.f5w24_prover.client_wallet.salts] using V2.ClientProof.d1 k s hk hs

/-- Axiom 5 discharged: `AspisV2Wrap2.is_valid_deposit_position_24` decides `lane_id < 8 ∧ leaf_index < 2^20`. -/
theorem wrap2_is_valid_deposit_position_24_spec (lane_id : Std.U8) (leaf_index : Std.U64) :
    AspisV2Wrap2.aspis_statement.poseidon24.is_valid_deposit_position_24 lane_id leaf_index =
      .ok (decide (lane_id.val < 8 ∧ leaf_index.val < 1048576)) := by
  unfold AspisV2Wrap2.aspis_statement.poseidon24.is_valid_deposit_position_24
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

/-- Axiom 6 discharged: `AspisV2Wrap2.derive_deposit_salt_24` matches Poseidon2-24 sponge under `DOMAIN_DEPOSIT_SALT`. -/
theorem wrap2_derive_deposit_salt_24_spec (lane_id : Std.U8) (leaf_index : Std.U64)
    (hl : lane_id.val < 8) (hi : leaf_index.val < 1048576) :
    ∃ v, AspisV2Wrap2.aspis_statement.poseidon24.derive_deposit_salt_24 lane_id leaf_index = .ok v ∧
      DigestCanonical v ∧
      digest24OfArray v =
        digestOfState24 (sponge 0x41530006
          [core.convert.num.FromU32U8.from lane_id, UScalar.cast .U32 leaf_index]) := by
  have hvalid : AspisV2Wrap2.aspis_statement.poseidon24.is_valid_deposit_position_24 lane_id leaf_index = .ok true := by
    rw [wrap2_is_valid_deposit_position_24_spec]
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
  have hdom_eq : AspisV2Wrap2.aspis_statement.poseidon24.DOMAIN_DEPOSIT_SALT =
      AspisV2Client.aspis_statement.poseidon24.DOMAIN_DEPOSIT_SALT := by
    with_unfolding_all rfl
  obtain ⟨v, hv, cv, ev⟩ := V2.ClientProof.hashDigest s
    AspisV2Client.aspis_statement.poseidon24.DOMAIN_DEPOSIT_SALT hdom hclean
    (by rw [hs_val]; simp) (by rw [hs_val]; simp)
  refine ⟨v, ?_, cv, ?_⟩
  · unfold AspisV2Wrap2.aspis_statement.poseidon24.derive_deposit_salt_24
    rw [hvalid, bind_ok]
    simp only [massert, ite_true, bind_ok, lift]
    rw [wrap2_hash_fields_24_eq_client, hdom_eq]
    exact hv
  · rw [ev, hs_val]
    unfold AspisV2Client.aspis_statement.poseidon24.DOMAIN_DEPOSIT_SALT
    rfl

/-- Axiom 7 discharged: `AspisV2Wrap2.note_commitment_24` matches Poseidon2-24 sponge under `DOMAIN_NOTE`. -/
theorem wrap2_note_commitment_24_spec (k s : Array U32 10#usize) (v a : Std.U32)
    (hk : Clean k.val) (hs : Clean s.val) (hv : v.val < P24) (ha : a.val < P24) :
    ∃ out, AspisV2Wrap2.aspis_statement.poseidon24.note_commitment_24 k v a s = .ok out ∧
      DigestCanonical out ∧
      digest24OfArray out = digestOfState24 (sponge 0x41530003 (k.val ++ s.val ++ [v, a])) := by
  rw [wrap2_note_commitment_24_eq_client]
  exact V2.ClientProof.commitment k s v a hk hs hv ha

/-! ## 2. Step 3B: Discharging the eighth axiom (`hash_to_digest24` → `derive_identity_key_24_with_digest`) -/

/-- Exact `Digest32` query made by `identity_block_24` for counter `ctr`. -/
theorem identity_block_24_spec {D : Type _} (inst : AspisV2Wrap2.aspis_core.digest.Digest32 D)
    (account_seed : Array Std.U8 32#usize) (ctr : Std.U32) (digest : D) :
    AspisV2Wrap2.note_format_v2.identity_block_24 inst account_seed ctr digest =
      inst.digest digest
        (Array.to_slice
          (Array.make 3#usize
            [ AspisV2Wrap2.note_format_v2.IDENTITY_KEY_24_DOMAIN,
              Array.to_slice (Array.make 4#usize
                [ UScalar.cast .U8 ctr,
                  UScalar.cast .U8 (Std.U32.wrapping_shr ctr 8#u32),
                  UScalar.cast .U8 (Std.U32.wrapping_shr ctr 16#u32),
                  UScalar.cast .U8 (Std.U32.wrapping_shr ctr 24#u32) ]),
              Array.to_slice account_seed ])) := by
  unfold AspisV2Wrap2.note_format_v2.identity_block_24
  simp only [lift, bind_ok]

/-- Every accepted step of the inner rejection-sampling loop writes a canonical limb `< P = 2^31 - 1`
    at index `i` (with no limb-9 clamp) and preserves all previously written limbs `j < i`. -/
theorem derive_identity_key_inner_body_preserves {D : Type}
    (inst : AspisV2Wrap2.aspis_core.digest.Digest32 D)
    (account_seed : Array Std.U8 32#usize) (digest : D)
    (i : Std.Usize) (hi : i.val < 10)
    (out out' : Array Std.U32 10#usize) (ctr ctr' : Std.U32)
    (block block' : Array Std.U8 32#usize) (widx widx' : Std.Usize)
    (acc acc' : Bool)
    (hprev : ∀ j : Nat, j < i.val → (out.val[j]!).val < 2147483647)
    (hacc_inv : acc = true → (out.val[i.val]!).val < 2147483647) :
    (AspisV2Wrap2.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
      inst account_seed digest i out ctr block widx acc =
      .ok (.cont (out', ctr', block', widx', acc')) →
      (∀ j : Nat, j < i.val → (out'.val[j]!).val < 2147483647) ∧
      (acc' = true → (out'.val[i.val]!).val < 2147483647)) ∧
    (AspisV2Wrap2.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
      inst account_seed digest i out ctr block widx acc =
      .ok (.done (out', ctr', block', widx')) →
      ∀ j : Nat, j < i.val + 1 → (out'.val[j]!).val < 2147483647) := by
  unfold AspisV2Wrap2.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
  by_cases ha : acc = true
  · subst ha
    simp only [ite_true]
    constructor
    · intro h
      have h' := Result.ok_injective h
      cases h'
    · intro h
      have h' := Result.ok_injective h
      injection h' with h'
      rcases Prod.mk.inj h' with ⟨rfl, _⟩
      intro j hj
      by_cases hlt : j < i.val
      · exact hprev j hlt
      · have hjeq : j = i.val := by omega
        subst hjeq
        exact hacc_inv rfl
  · have hfalse : acc = false := Bool.eq_false_iff.mpr ha
    subst hfalse
    simp only [Bool.false_eq_true, ite_false]
    constructor
    · intro hstep
      obtain ⟨⟨ctr1, block1, widx1⟩, _, hstep⟩ := result_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      obtain ⟨v0, _, hstep⟩ := result_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      obtain ⟨v1, _, hstep⟩ := result_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      obtain ⟨v2, _, hstep⟩ := result_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      obtain ⟨v3, _, hstep⟩ := result_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      split at hstep
      · rename_i hltP
        obtain ⟨a, hupd, hstep⟩ := result_bind_eq_ok hstep
        have h' := Result.ok_injective hstep
        injection h' with h'
        rcases Prod.mk.inj h' with ⟨rfl, _⟩
        have h10 : (10#usize).val = 10 := rfl
        have hilen : i.val < out.val.length := by rw [out.property, h10]; exact hi
        let maskedVal : Std.U32 :=
          (((UScalar.cast .U32 v0 ||| Std.U32.wrapping_shl (UScalar.cast .U32 v1) 8#u32) |||
             Std.U32.wrapping_shl (UScalar.cast .U32 v2) 16#u32) |||
            Std.U32.wrapping_shl (UScalar.cast .U32 v3) 24#u32) &&& 2147483647#u32
        have ha_val : a.val = out.val.set i.val maskedVal := by
          unfold Array.update at hupd
          have hget : out[i]? = some out.val[i.val] := by
            change out.val[i.val]? = some out.val[i.val]
            exact List.getElem?_eq_getElem hilen
          rw [hget] at hupd
          have hupd' := Result.ok_injective hupd
          rw [← hupd', Array.from_val]
        have hP : (AspisV2Wrap2.aspis_core.field.P).val = 2147483647 := by
          unfold AspisV2Wrap2.aspis_core.field.P; decide
        have hm : maskedVal.val < 2147483647 := by
          change maskedVal.val < (AspisV2Wrap2.aspis_core.field.P).val at hltP
          rw [hP] at hltP
          exact hltP
        constructor
        · intro j hj
          have hjlen0 : j < out.val.length := by rw [out.property, h10]; omega
          have hjlen_set : j < (out.val.set i.val maskedVal).length := by
            rw [List.length_set]; exact hjlen0
          rw [ha_val, getElem!_pos (out.val.set i.val maskedVal) j hjlen_set,
            List.getElem_set_ne (by omega)]
          have hpj := hprev j hj
          rwa [getElem!_pos out.val j hjlen0] at hpj
        · intro _
          have hilen_set : i.val < (out.val.set i.val maskedVal).length := by
            rw [List.length_set]; exact hilen
          rw [ha_val, getElem!_pos (out.val.set i.val maskedVal) i.val hilen_set,
            List.getElem_set_self hilen_set]
          exact hm
      · have h' := Result.ok_injective hstep
        injection h' with h'
        rcases Prod.mk.inj h' with ⟨rfl, _, _, _, rfl⟩
        exact ⟨hprev, fun h => Bool.noConfusion h⟩
    · intro hstep
      obtain ⟨⟨ctr1, block1, widx1⟩, _, hstep⟩ := result_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      obtain ⟨v0, _, hstep⟩ := result_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      obtain ⟨v1, _, hstep⟩ := result_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      obtain ⟨v2, _, hstep⟩ := result_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      obtain ⟨v3, _, hstep⟩ := result_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      have hstep := lift_bind_eq_ok hstep
      split at hstep
      · obtain ⟨_, _, hstep⟩ := result_bind_eq_ok hstep
        have h' := Result.ok_injective hstep
        cases h'
      · have h' := Result.ok_injective hstep
        cases h'

/-- Axiom 8 discharged: any terminating output of `derive_identity_key_24_with_digest` is canonical
    in `M31^10` (`out[j] < 2^31 - 1` for all `0 ≤ j < 10`), using only the `Digest32` provider. -/
theorem derive_identity_key_24_with_digest_canonical {D : Type}
    (inst : AspisV2Wrap2.aspis_core.digest.Digest32 D)
    (account_seed : Array Std.U8 32#usize) (digest : D)
    (out : Array Std.U32 10#usize)
    (hrun : AspisV2Wrap2.note_format_v2.derive_identity_key_24_with_digest inst account_seed digest = .ok out) :
    DigestCanonical out := by
  unfold AspisV2Wrap2.note_format_v2.derive_identity_key_24_with_digest at hrun
  obtain ⟨⟨out1, block1⟩, houter, hrest⟩ := result_bind_eq_ok hrun
  obtain ⟨_, _, hfin⟩ := result_bind_eq_ok hrest
  have hout_eq : out1 = out := Result.ok_injective hfin
  subst hout_eq
  have hinv := loop_invariant
    (body := fun (st : (Array Std.U32 10#usize) × Std.U32 × (Array Std.U8 32#usize) × Std.Usize × Std.Usize) =>
      AspisV2Wrap2.note_format_v2.derive_identity_key_24_with_digest_loop0.body
        inst account_seed digest st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2)
    (P := fun st => st.2.2.2.2.val ≤ 10 ∧ ∀ j : Nat, j < st.2.2.2.2.val → (st.1.val[j]!).val < 2147483647)
    (Q := fun r => ∀ j : Nat, j < 10 → (r.1.val[j]!).val < 2147483647)
    (by
      rintro ⟨o, c, b, w, idx⟩ ⟨o', c', b', w', idx'⟩ ⟨hle, hprev⟩ hstep
      dsimp only at hle hprev hstep ⊢
      unfold AspisV2Wrap2.note_format_v2.derive_identity_key_24_with_digest_loop0.body at hstep
      by_cases hlt : idx < 10#usize
      · have hlt_nat : idx.val < 10 := hlt
        simp only [hlt, ite_true] at hstep
        obtain ⟨⟨o1, c1, b1, w1⟩, hinner, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep
        have h' := Result.ok_injective hstep
        injection h' with h'
        rcases Prod.mk.inj h' with ⟨ho1, h2⟩
        rcases Prod.mk.inj h2 with ⟨hc1, h3⟩
        rcases Prod.mk.inj h3 with ⟨hb1, h4⟩
        rcases Prod.mk.inj h4 with ⟨hw1, hidx'⟩
        subst ho1; subst hc1; subst hb1; subst hw1; subst hidx'
        have hidx1 : (Std.Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
          rw [Std.Usize.wrapping_add_val_eq]
          have hlt_sz : idx.val + 1 < UScalar.size .Usize := by
            rw [UScalar.size]
            exact V2.ProverRefine4.usize_lt_pow_big (idx.val + 1) (by omega)
          exact Nat.mod_eq_of_lt hlt_sz
        have hpost := loop_invariant
          (body := fun (ist : (Array Std.U32 10#usize) × Std.U32 × (Array Std.U8 32#usize) × Std.Usize × Bool) =>
            AspisV2Wrap2.note_format_v2.derive_identity_key_24_with_digest_loop0_loop0.body
              inst account_seed digest idx ist.1 ist.2.1 ist.2.2.1 ist.2.2.2.1 ist.2.2.2.2)
          (P := fun ist =>
            (∀ j : Nat, j < idx.val → (ist.1.val[j]!).val < 2147483647) ∧
            (ist.2.2.2.2 = true → (ist.1.val[idx.val]!).val < 2147483647))
          (Q := fun ir => ∀ j : Nat, j < idx.val + 1 → (ir.1.val[j]!).val < 2147483647)
          (fun ist ist' hP hb =>
            (derive_identity_key_inner_body_preserves inst account_seed digest idx hlt_nat
              ist.1 ist'.1 ist.2.1 ist'.2.1 ist.2.2.1 ist'.2.2.1 ist.2.2.2.1 ist'.2.2.2.1
              ist.2.2.2.2 ist'.2.2.2.2 hP.1 hP.2).1 hb)
          (fun ist ir hP hb =>
            (derive_identity_key_inner_body_preserves inst account_seed digest idx hlt_nat
              ist.1 ir.1 ist.2.1 ir.2.1 ist.2.2.1 ir.2.2.1 ist.2.2.2.1 ir.2.2.2
              ist.2.2.2.2 false hP.1 hP.2).2 hb)
          (o, c, b, w, false) (o1, c1, b1, w1)
          ⟨hprev, fun h => Bool.noConfusion h⟩ hinner
        refine ⟨by rw [hidx1]; omega, ?_⟩
        intro j hj
        rw [hidx1] at hj
        exact hpost j hj
      · simp only [hlt, ite_false] at hstep
        have h' := Result.ok_injective hstep
        cases h')
    (by
      rintro ⟨o, c, b, w, idx⟩ ⟨o', b'⟩ ⟨hle, hprev⟩ hstep
      dsimp only at hle hprev hstep ⊢
      unfold AspisV2Wrap2.note_format_v2.derive_identity_key_24_with_digest_loop0.body at hstep
      by_cases hlt : idx < 10#usize
      · simp only [hlt, ite_true] at hstep
        obtain ⟨⟨_, _, _, _⟩, _, hstep⟩ := result_bind_eq_ok hstep
        have hstep := lift_bind_eq_ok hstep
        have h' := Result.ok_injective hstep
        cases h'
      · have hge : 10 ≤ idx.val := by
          change ¬ idx.val < (10#usize).val at hlt
          scalar_tac
        have heq10 : idx.val = 10 := by omega
        simp only [hlt, ite_false] at hstep
        have h' := Result.ok_injective hstep
        injection h' with h'
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        simpa [heq10] using hprev)
    (_, 0#u32, _, 8#usize, 0#usize) (out1, block1)
    ⟨by decide, fun j hj => by change j < 0 at hj; omega⟩ houter
  intro j
  have hjlen : j.val < out1.val.length := by rw [out1.property]; exact j.isLt
  have h := hinv j.val j.isLt
  dsimp only at h
  have hg : out1.val[j.val]! = out1.val[j.val] := getElem!_pos out1.val j.val hjlen
  rw [hg] at h
  unfold P24
  exact h

/-! ## 3. Pure `local_payment_v2` & `browser_payment_v2` wrapper specifications -/

theorem assemble_withdrawal_public_24_spec
    (pool domain : Array Std.U8 32#usize) (anchor_seq : Std.U64)
    (anchor_root nullifier : Array Std.U32 10#usize) (asset_id amount : Std.U32)
    (dest : Array Std.U8 32#usize) (change_cm : Array Std.U32 10#usize)
    (fee : Std.U32) (fee_payout delivery : Array Std.U8 32#usize) :
    AspisV2Wrap2.local_payment_v2.assemble_withdrawal_public_24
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
    AspisV2Wrap2.local_payment_v2.assemble_transfer_public_24
      pool domain anchor_seq anchor_root nullifier asset_id rec_cm change_cm fee fee_payout delivery =
      .ok { pool := pool, deployment_domain := domain, anchor_sequence := anchor_seq,
            anchor_root := anchor_root, nullifier := nullifier, asset_id := asset_id,
            recipient_commitment := rec_cm, change_commitment := change_cm,
            fee_amount := fee, fee_payout_token_account := fee_payout, delivery_digest := delivery } :=
  rfl

theorem assemble_and_hash_request_24_with_digest_ok_spec {D : Type _}
    (inst : AspisV2Wrap2.aspis_core.digest.Digest32 D)
    (profile release pool : Array Std.U8 32#usize)
    (lane : Std.U8) (ckpt_seq : Std.U64)
    (payment : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24)
    (digest : D) (req_bytes : Array Std.U8 429#usize) (req_hash : Array Std.U8 32#usize)
    (henc : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode
      { verifier_profile := profile, verifier_release := release, pool := pool,
        output_lane := lane, checkpoint_sequence := ckpt_seq, payment := payment } = .ok (.Ok req_bytes))
    (hhash : inst.digest digest (Array.to_slice (Array.make 1#usize [Array.to_slice req_bytes])) = .ok req_hash) :
    AspisV2Wrap2.local_payment_v2.assemble_and_hash_request_24_with_digest
      inst profile release pool lane ckpt_seq payment digest =
      .ok (.Ok ({ verifier_profile := profile, verifier_release := release, pool := pool,
                  output_lane := lane, checkpoint_sequence := ckpt_seq, payment := payment }, req_hash)) := by
  unfold AspisV2Wrap2.local_payment_v2.assemble_and_hash_request_24_with_digest
  simp only [henc, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift, hhash]

theorem check_carrier_digest_24_loop_spec (a b : Array Std.U8 32#usize) :
    ∀ k : Nat, k ≤ 32 → ∀ (eq : Bool) (i : Std.Usize),
      i.val + k = 32 →
      AspisV2Wrap2.local_payment_v2.check_carrier_digest_24_loop a b eq i =
        .ok (eq && decide (∀ j : Nat, i.val ≤ j → j < 32 → a.val[j]! = b.val[j]!)) := by
  intro k
  induction k with
  | zero =>
    intro _ eq i hi
    unfold AspisV2Wrap2.local_payment_v2.check_carrier_digest_24_loop
    rw [loop.eq_1]
    unfold AspisV2Wrap2.local_payment_v2.check_carrier_digest_24_loop.body
    have hge : ¬ i < 32#usize := by scalar_tac
    simp only [hge, ite_false, bind_ok]
    congr 1
    have hall : ∀ j : Nat, i.val ≤ j → j < 32 → a.val[j]! = b.val[j]! := fun j h1 h2 => by omega
    rw [decide_eq_true hall, Bool.and_true]
  | succ k ih =>
    intro hle eq i hi
    unfold AspisV2Wrap2.local_payment_v2.check_carrier_digest_24_loop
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
        rw [UScalar.size]
        exact V2.ProverRefine4.usize_lt_pow_big (i.val + 1) (by omega)
      exact Nat.mod_eq_of_lt hlt_sz
    have hbody_eq :
        AspisV2Wrap2.local_payment_v2.check_carrier_digest_24_loop.body a b eq i =
          .ok (ControlFlow.cont (if a.val[i.val] != b.val[i.val] then false else eq,
            i.wrapping_add 1#usize)) := by
      unfold AspisV2Wrap2.local_payment_v2.check_carrier_digest_24_loop.body
      simp only [hlt, ite_true, hra, hrb, bind_ok, lift]
      by_cases hne : a.val[i.val] != b.val[i.val] <;> simp [hne]
    dsimp only
    rw [hbody_eq, bind_ok]
    change AspisV2Wrap2.local_payment_v2.check_carrier_digest_24_loop a b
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
        intro h
        have := h i.val (le_refl _) (by omega)
        rw [ha_get, hb_get] at this
        exact heq this
      rw [decide_eq_false hnot, Bool.and_false]

theorem check_carrier_digest_24_iff (a b : Array Std.U8 32#usize) :
    AspisV2Wrap2.local_payment_v2.check_carrier_digest_24 a b = .ok (decide (a = b)) := by
  unfold AspisV2Wrap2.local_payment_v2.check_carrier_digest_24
  rw [check_carrier_digest_24_loop_spec a b 32 (le_refl _) true 0#usize (by simp)]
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

theorem push_slice_loop_spec (src : Slice Std.U8) :
    ∀ k : Nat, ∀ (out : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val + k = src.val.length →
      out.val.length + k ≤ Std.Usize.max →
      ∃ out', AspisV2Wrap2.browser_payment_v2.push_slice_loop out src i = .ok out' ∧
        out'.val = out.val ++ src.val.drop i.val := by
  intro k
  induction k with
  | zero =>
    intro out i hi _
    refine ⟨out, ?_, ?_⟩
    · unfold AspisV2Wrap2.browser_payment_v2.push_slice_loop
      rw [loop.eq_1]
      unfold AspisV2Wrap2.browser_payment_v2.push_slice_loop.body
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
    have hlt_max : out.val.length < Std.Usize.max := by omega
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
    · unfold AspisV2Wrap2.browser_payment_v2.push_slice_loop
      rw [loop.eq_1]
      have hbody_eq :
          AspisV2Wrap2.browser_payment_v2.push_slice_loop.body src out i =
            .ok (ControlFlow.cont (out1, i.wrapping_add 1#usize)) := by
        unfold AspisV2Wrap2.browser_payment_v2.push_slice_loop.body
        simp only [hlt, ite_true, hidx, bind_ok, hpush, lift]
      dsimp only
      rw [hbody_eq, bind_ok]
      exact hrest
    · rw [hout', hout1, hi1_val, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hilen]

theorem push_slice_spec (out : alloc.vec.Vec Std.U8) (src : Slice Std.U8)
    (hcap : out.val.length + src.val.length ≤ Std.Usize.max) :
    ∃ out', AspisV2Wrap2.browser_payment_v2.push_slice out src = .ok out' ∧
      out'.val = out.val ++ src.val := by
  simpa using push_slice_loop_spec src src.val.length out 0#usize (by simp) hcap

/-- Exact proof-size constant in `AspisV2Wrap2`: `PROOF_BYTES = ok 65372#usize`. -/
theorem wrap2_proof_bytes_eq :
    AspisV2Wrap2.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES = .ok 65372#usize := by
  have heq : AspisV2Wrap2.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES =
      AspisV2Prover.f5w24_format.PROOF_BYTES := by
    simp only [
      AspisV2Wrap2.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES,
      AspisV2Wrap2.aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY,
      AspisV2Wrap2.aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES,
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

/-- On prover error, `prove_payment_for_publication_24_with_digest` fails closed with `PublicationError24.Prover e`. -/
theorem prove_payment_for_publication_24_prover_err {P D : Type _}
    (pInst : AspisV2Wrap2.browser_payment_v2.Prover24 P)
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 D)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) (prover prover1 : P) (digest : D)
    (e : AspisV2Wrap2.aspis_r1_cost_probe.verifier.Error)
    (hprove : pInst.prove prover stmt tr .S2 = .ok (.Err e, prover1)) :
    AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
      pInst dInst req stmt tr hints carrier prover digest =
      .ok (.Err (.Prover e), prover1) := by
  unfold AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
  rw [hprove, bind_ok]
  rfl

/-- On wrong proof length (`≠ 65372`), `prove_payment_for_publication_24_with_digest` rejects with `ProofLength`. -/
theorem prove_payment_for_publication_24_bad_len {P D : Type _}
    (pInst : AspisV2Wrap2.browser_payment_v2.Prover24 P)
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 D)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) (prover prover1 : P) (digest : D)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (hprove : pInst.prove prover stmt tr .S2 = .ok (.Ok (proof, ranks, attempt), prover1))
    (hlen : proof.val.length ≠ 65372) :
    AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
      pInst dInst req stmt tr hints carrier prover digest =
      .ok (.Err .ProofLength, prover1) := by
  unfold AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
  have hne : (alloc.vec.Vec.len proof != 65372#usize) = true := by
    apply bne_iff_ne.mpr
    intro h
    apply hlen
    exact congrArg UScalar.val h
  rw [hprove, bind_ok]
  have hstep :
      (Std.bind AspisV2Wrap2.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES fun i =>
        if (proof.len != i) = true then
          ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.ProofLength, prover1)
        else
          Std.bind (AspisV2Wrap2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
            dInst stmt (alloc.vec.Vec.deref proof) digest) fun r1 =>
          match r1 with
          | core.result.Result.Ok _ =>
            Std.bind (AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req) fun r2 =>
            match r2 with
            | core.result.Result.Ok req_b =>
              Std.bind (AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
                stmt.transition.candidate_afterstate) fun after_b =>
              if carrier.len > 65535#usize then
                ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.CarrierLength, prover1)
              else
                do
                  let carrier_len ← lift (UScalar.cast .U16 carrier.len)
                  let i3 ← lift (UScalar.cast .U8 carrier_len)
                  let i4 ← lift (Std.U16.wrapping_shr carrier_len 8#u32)
                  let i5 ← lift (UScalar.cast .U8 i4)
                  let s1 ← lift (Array.to_slice req_b)
                  let i7 ← lift (Std.Usize.wrapping_add 8#usize s1.len)
                  let s2 ← lift (Array.to_slice after_b)
                  let i9 ← lift (Std.Usize.wrapping_add i7 s2.len)
                  let i10 ← lift (Std.Usize.wrapping_add i9 proof.len)
                  let i11 ← lift (Std.Usize.wrapping_add i10 4#usize)
                  let i12 ← lift (Std.Usize.wrapping_add i11 2#usize)
                  let i14 ← lift (Std.Usize.wrapping_add i12 carrier.len)
                  let s3 ← lift (Array.to_slice AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC)
                  let body1 ← AspisV2Wrap2.browser_payment_v2.push_slice (alloc.vec.Vec.with_capacity Std.U8 i14) s3
                  let s4 ← lift (Array.to_slice req_b)
                  let body2 ← AspisV2Wrap2.browser_payment_v2.push_slice body1 s4
                  let s5 ← lift (Array.to_slice after_b)
                  let body3 ← AspisV2Wrap2.browser_payment_v2.push_slice body2 s5
                  let body4 ← AspisV2Wrap2.browser_payment_v2.push_slice body3 (alloc.vec.Vec.deref proof)
                  let s7 ← lift (Array.to_slice hints)
                  let body5 ← AspisV2Wrap2.browser_payment_v2.push_slice body4 s7
                  let s8 ← lift (Array.to_slice (Array.make 2#usize [i3, i5]))
                  let body6 ← AspisV2Wrap2.browser_payment_v2.push_slice body5 s8
                  let body7 ← AspisV2Wrap2.browser_payment_v2.push_slice body6 carrier
                  ok (core.result.Result.Ok
                    ({ body := body7, proof_bytes := proof.len, attempt := attempt } :
                      AspisV2Wrap2.browser_payment_v2.Publication24), prover1)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.EncodeRequest, prover1)
          | core.result.Result.Err e =>
            ok (core.result.Result.Err (AspisV2Wrap2.browser_payment_v2.PublicationError24.Verify e), prover1)) =
      ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.ProofLength, prover1) := by
    rw [wrap2_proof_bytes_eq, bind_ok]
    simp only [hne, ite_true]
  exact hstep

/-- On verifier rejection, `prove_payment_for_publication_24_with_digest` rejects with `Verify e`. -/
theorem prove_payment_for_publication_24_verify_err {P D : Type _}
    (pInst : AspisV2Wrap2.browser_payment_v2.Prover24 P)
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 D)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) (prover prover1 : P) (digest : D)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (ve : AspisV2Wrap2.aspis_r1_cost_probe.verifier.Error)
    (hprove : pInst.prove prover stmt tr .S2 = .ok (.Ok (proof, ranks, attempt), prover1))
    (hlen : proof.val.length = 65372)
    (hver : AspisV2Wrap2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
      dInst stmt (alloc.vec.Vec.deref proof) digest = .ok (.Err ve)) :
    AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
      pInst dInst req stmt tr hints carrier prover digest =
      .ok (.Err (.Verify ve), prover1) := by
  unfold AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
  have hlen_eq : alloc.vec.Vec.len proof = 65372#usize := UScalar.eq_of_val_eq hlen
  rw [hprove, bind_ok]
  have hstep :
      (Std.bind AspisV2Wrap2.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES fun i =>
        if (proof.len != i) = true then
          ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.ProofLength, prover1)
        else
          Std.bind (AspisV2Wrap2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
            dInst stmt (alloc.vec.Vec.deref proof) digest) fun r1 =>
          match r1 with
          | core.result.Result.Ok _ =>
            Std.bind (AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req) fun r2 =>
            match r2 with
            | core.result.Result.Ok req_b =>
              Std.bind (AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
                stmt.transition.candidate_afterstate) fun after_b =>
              if carrier.len > 65535#usize then
                ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.CarrierLength, prover1)
              else
                do
                  let carrier_len ← lift (UScalar.cast .U16 carrier.len)
                  let i3 ← lift (UScalar.cast .U8 carrier_len)
                  let i4 ← lift (Std.U16.wrapping_shr carrier_len 8#u32)
                  let i5 ← lift (UScalar.cast .U8 i4)
                  let s1 ← lift (Array.to_slice req_b)
                  let i7 ← lift (Std.Usize.wrapping_add 8#usize s1.len)
                  let s2 ← lift (Array.to_slice after_b)
                  let i9 ← lift (Std.Usize.wrapping_add i7 s2.len)
                  let i10 ← lift (Std.Usize.wrapping_add i9 proof.len)
                  let i11 ← lift (Std.Usize.wrapping_add i10 4#usize)
                  let i12 ← lift (Std.Usize.wrapping_add i11 2#usize)
                  let i14 ← lift (Std.Usize.wrapping_add i12 carrier.len)
                  let s3 ← lift (Array.to_slice AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC)
                  let body1 ← AspisV2Wrap2.browser_payment_v2.push_slice (alloc.vec.Vec.with_capacity Std.U8 i14) s3
                  let s4 ← lift (Array.to_slice req_b)
                  let body2 ← AspisV2Wrap2.browser_payment_v2.push_slice body1 s4
                  let s5 ← lift (Array.to_slice after_b)
                  let body3 ← AspisV2Wrap2.browser_payment_v2.push_slice body2 s5
                  let body4 ← AspisV2Wrap2.browser_payment_v2.push_slice body3 (alloc.vec.Vec.deref proof)
                  let s7 ← lift (Array.to_slice hints)
                  let body5 ← AspisV2Wrap2.browser_payment_v2.push_slice body4 s7
                  let s8 ← lift (Array.to_slice (Array.make 2#usize [i3, i5]))
                  let body6 ← AspisV2Wrap2.browser_payment_v2.push_slice body5 s8
                  let body7 ← AspisV2Wrap2.browser_payment_v2.push_slice body6 carrier
                  ok (core.result.Result.Ok
                    ({ body := body7, proof_bytes := proof.len, attempt := attempt } :
                      AspisV2Wrap2.browser_payment_v2.Publication24), prover1)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.EncodeRequest, prover1)
          | core.result.Result.Err e =>
            ok (core.result.Result.Err (AspisV2Wrap2.browser_payment_v2.PublicationError24.Verify e), prover1)) =
      ok (core.result.Result.Err (AspisV2Wrap2.browser_payment_v2.PublicationError24.Verify ve), prover1) := by
    rw [wrap2_proof_bytes_eq, bind_ok]
    simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hver, bind_ok]
  exact hstep

/-- Exact `AS2REL01` framed relayer payload bytes (pure function of public inputs and proof bytes,
    completely independent of private prover `_ranks`). -/
def expectedRelayBody
    (req_bytes : Array Std.U8 429#usize) (after_bytes : Array Std.U8 848#usize)
    (proof_bytes : List Std.U8) (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) : List Std.U8 :=
  let clen : Std.U16 := UScalar.cast .U16 carrier.len
  let lo : Std.U8 := UScalar.cast .U8 clen
  let hi : Std.U8 := UScalar.cast .U8 (Std.U16.wrapping_shr clen 8#u32)
  AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.val ++
    req_bytes.val ++ after_bytes.val ++ proof_bytes ++ hints.val ++ [lo, hi] ++ carrier.val

/-- Exact success specification for `prove_payment_for_publication_24_with_digest`:
    produces `Publication24` with `proof_bytes = 65372#usize`, exact `AS2REL01` framed `body`
    (independent of `_ranks`), and the prover's `attempt` index. -/
theorem prove_payment_for_publication_24_ok_spec {P D : Type}
    (pInst : AspisV2Wrap2.browser_payment_v2.Prover24 P)
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 D)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) (prover prover1 : P) (digest : D)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (req_bytes : Array Std.U8 429#usize) (after_bytes : Array Std.U8 848#usize)
    (hprove : pInst.prove prover stmt tr .S2 = .ok (.Ok (proof, ranks, attempt), prover1))
    (hlen : proof.val.length = 65372)
    (hver : AspisV2Wrap2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
      dInst stmt (alloc.vec.Vec.deref proof) digest = .ok (.Ok ()))
    (henc : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req =
      .ok (.Ok req_bytes))
    (hafter : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
      stmt.transition.candidate_afterstate = .ok after_bytes)
    (hcar : carrier.val.length ≤ 65535) :
    ∃ pub, AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
      pInst dInst req stmt tr hints carrier prover digest = .ok (.Ok pub, prover1) ∧
      pub.proof_bytes = 65372#usize ∧
      pub.attempt = attempt ∧
      pub.body.val = expectedRelayBody req_bytes after_bytes proof.val hints carrier := by
  unfold AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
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
  have hinit_val : initVec.val = [] := by
    simp [initVec, alloc.vec.Vec.with_capacity]
  obtain ⟨b1, hb1, hv1⟩ := push_slice_spec initVec
    (Array.to_slice AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC)
    (by simp [hinit_val, Array.to_slice, AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.property]; omega)
  obtain ⟨b2, hb2, hv2⟩ := push_slice_spec b1 (Array.to_slice req_bytes)
    (by simp [hv1, hinit_val, Array.to_slice, AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property]; omega)
  obtain ⟨b3, hb3, hv3⟩ := push_slice_spec b2 (Array.to_slice after_bytes)
    (by simp [hv2, hv1, hinit_val, Array.to_slice, AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property]; omega)
  obtain ⟨b4, hb4, hv4⟩ := push_slice_spec b3 (alloc.vec.Vec.deref proof)
    (by simp [hv3, hv2, hv1, hinit_val, Array.to_slice, alloc.vec.Vec.deref, AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property, hlen]; omega)
  obtain ⟨b5, hb5, hv5⟩ := push_slice_spec b4 (Array.to_slice hints)
    (by simp [hv4, hv3, hv2, hv1, hinit_val, Array.to_slice, alloc.vec.Vec.deref, AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property, hlen, hints.property]; omega)
  let clen : Std.U16 := UScalar.cast .U16 carrier.len
  let clenArr : Array Std.U8 2#usize := Array.make 2#usize
    [UScalar.cast .U8 clen, UScalar.cast .U8 (Std.U16.wrapping_shr clen 8#u32)]
  obtain ⟨b6, hb6, hv6⟩ := push_slice_spec b5 (Array.to_slice clenArr)
    (by simp [hv5, hv4, hv3, hv2, hv1, hinit_val, Array.to_slice, alloc.vec.Vec.deref, AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property, hlen, hints.property, clenArr.property]; omega)
  obtain ⟨b7, hb7, hv7⟩ := push_slice_spec b6 carrier
    (by simp [hv6, hv5, hv4, hv3, hv2, hv1, hinit_val, Array.to_slice, alloc.vec.Vec.deref, AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property, hlen, hints.property, clenArr.property]; omega)
  refine ⟨{ body := b7, proof_bytes := 65372#usize, attempt := attempt }, ?_, rfl, rfl, ?_⟩
  · rw [hprove, bind_ok]
    have hstep1 :
        (do let i ← AspisV2Wrap2.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES
            if (proof.len != i) = true then
              ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.ProofLength, prover1)
            else do
              let r1 ← AspisV2Wrap2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
                dInst stmt (alloc.vec.Vec.deref proof) digest
              match r1 with
              | core.result.Result.Ok _ => do
                let r2 ← AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req
                match r2 with
                | core.result.Result.Ok req_b => do
                  let after_b ← AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
                    stmt.transition.candidate_afterstate
                  if carrier.len > 65535#usize then
                    ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.CarrierLength, prover1)
                  else do
                    let carrier_len ← lift (UScalar.cast .U16 carrier.len)
                    let i3 ← lift (UScalar.cast .U8 carrier_len)
                    let i4 ← lift (Std.U16.wrapping_shr carrier_len 8#u32)
                    let i5 ← lift (UScalar.cast .U8 i4)
                    let s1 ← lift (Array.to_slice req_b)
                    let i7 ← lift (Std.Usize.wrapping_add 8#usize s1.len)
                    let s2 ← lift (Array.to_slice after_b)
                    let i9 ← lift (Std.Usize.wrapping_add i7 s2.len)
                    let i10 ← lift (Std.Usize.wrapping_add i9 proof.len)
                    let i11 ← lift (Std.Usize.wrapping_add i10 4#usize)
                    let i12 ← lift (Std.Usize.wrapping_add i11 2#usize)
                    let i14 ← lift (Std.Usize.wrapping_add i12 carrier.len)
                    let s3 ← lift (Array.to_slice AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC)
                    let body1 ← AspisV2Wrap2.browser_payment_v2.push_slice (alloc.vec.Vec.with_capacity Std.U8 i14) s3
                    let s4 ← lift (Array.to_slice req_b)
                    let body2 ← AspisV2Wrap2.browser_payment_v2.push_slice body1 s4
                    let s5 ← lift (Array.to_slice after_b)
                    let body3 ← AspisV2Wrap2.browser_payment_v2.push_slice body2 s5
                    let body4 ← AspisV2Wrap2.browser_payment_v2.push_slice body3 (alloc.vec.Vec.deref proof)
                    let s7 ← lift (Array.to_slice hints)
                    let body5 ← AspisV2Wrap2.browser_payment_v2.push_slice body4 s7
                    let s8 ← lift (Array.to_slice (Array.make 2#usize [i3, i5]))
                    let body6 ← AspisV2Wrap2.browser_payment_v2.push_slice body5 s8
                    let body7 ← AspisV2Wrap2.browser_payment_v2.push_slice body6 carrier
                    ok (core.result.Result.Ok
                      ({ body := body7, proof_bytes := proof.len, attempt := attempt } :
                        AspisV2Wrap2.browser_payment_v2.Publication24), prover1)
                | core.result.Result.Err _ =>
                  ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.EncodeRequest, prover1)
              | core.result.Result.Err e =>
                ok (core.result.Result.Err (AspisV2Wrap2.browser_payment_v2.PublicationError24.Verify e), prover1)) =
        ok (core.result.Result.Ok
          ({ body := b7, proof_bytes := 65372#usize, attempt := attempt } :
            AspisV2Wrap2.browser_payment_v2.Publication24), prover1) := by
      rw [wrap2_proof_bytes_eq, bind_ok]
      simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hver, bind_ok,
        henc, hafter, hcar_not_gt, lift]
      change (do
        let body1 ← AspisV2Wrap2.browser_payment_v2.push_slice initVec (Array.to_slice AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC)
        let body2 ← AspisV2Wrap2.browser_payment_v2.push_slice body1 (Array.to_slice req_bytes)
        let body3 ← AspisV2Wrap2.browser_payment_v2.push_slice body2 (Array.to_slice after_bytes)
        let body4 ← AspisV2Wrap2.browser_payment_v2.push_slice body3 (alloc.vec.Vec.deref proof)
        let body5 ← AspisV2Wrap2.browser_payment_v2.push_slice body4 (Array.to_slice hints)
        let body6 ← AspisV2Wrap2.browser_payment_v2.push_slice body5 (Array.to_slice clenArr)
        let body7 ← AspisV2Wrap2.browser_payment_v2.push_slice body6 carrier
        ok (core.result.Result.Ok
          ({ body := body7, proof_bytes := 65372#usize, attempt := attempt } :
            AspisV2Wrap2.browser_payment_v2.Publication24), prover1)) = _
      refine (congrArg (fun x => Std.bind x _) hb1).trans ((bind_ok b1 _).trans ?_)
      refine (congrArg (fun x => Std.bind x _) hb2).trans ((bind_ok b2 _).trans ?_)
      refine (congrArg (fun x => Std.bind x _) hb3).trans ((bind_ok b3 _).trans ?_)
      refine (congrArg (fun x => Std.bind x _) hb4).trans ((bind_ok b4 _).trans ?_)
      refine (congrArg (fun x => Std.bind x _) hb5).trans ((bind_ok b5 _).trans ?_)
      refine (congrArg (fun x => Std.bind x _) hb6).trans ((bind_ok b6 _).trans ?_)
      refine (congrArg (fun x => Std.bind x _) hb7).trans ((bind_ok b7 _).trans rfl)
    exact hstep1
  · simp only [hv7, hv6, hv5, hv4, hv3, hv2, hv1, hinit_val, List.nil_append, Array.to_slice,
      alloc.vec.Vec.deref, Slice.from_val, Array.from_val, clenArr, Array.make,
      expectedRelayBody, clen, List.append_assoc]

/-- Recovering the 65,372-byte proof from `expectedRelayBody` at fixed offset `1285 = 8 + 429 + 848`. -/
theorem proof_of_expectedRelayBody
    (req_bytes : Array Std.U8 429#usize) (after_bytes : Array Std.U8 848#usize)
    (proof_bytes : List Std.U8) (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (hlen : proof_bytes.length = 65372) :
    ((expectedRelayBody req_bytes after_bytes proof_bytes hints carrier).drop 1285).take 65372 =
      proof_bytes := by
  have hpre : (AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.val ++ req_bytes.val ++ after_bytes.val).length = 1285 := by
    simp [AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.property, req_bytes.property, after_bytes.property]
  let clen : Std.U16 := UScalar.cast .U16 carrier.len
  let lo : Std.U8 := UScalar.cast .U8 clen
  let hi : Std.U8 := UScalar.cast .U8 (Std.U16.wrapping_shr clen 8#u32)
  have h1 :
      expectedRelayBody req_bytes after_bytes proof_bytes hints carrier =
      (AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC.val ++ req_bytes.val ++ after_bytes.val) ++
        (proof_bytes ++ (hints.val ++ [lo, hi] ++ carrier.val)) := by
    simp [expectedRelayBody, clen, lo, hi, List.append_assoc]
  rw [h1, List.drop_left' hpre, List.take_left' hlen]

/-! ## 4. Step 1 bridge: emitted `AspisV2Client.wallet_driver.prove_f5w24_with_master_seed` -/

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

end V2.Wrap2
