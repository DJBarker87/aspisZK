import CompilerRowValueEntry22
import AspisHonestWalletHonest
import G37PublicWire

/-! G37 Part 3: Unfolding `compile_pool_v1_pair_forest_private_transfer_merged_c1_v1` and
`compile_pool_v1_pair_forest_withdrawal_merged_c1_v1` to extract all compiler-enforced
public/value/binding/canonicality checks:
- `0 < w.input.pair.value.val < 2^30` (`pair_trace.rs:508`)
- `0 < w.recipient.value.val < 2^30` (transfer, `pair_forest_trace.rs:661`)
- `0 < p.amount.val < 2^30` (withdrawal, `payment_relation.rs:258`)
- `w.change.value.val < 2^30`, `p.fee_amount.val < 2^30`, `CanonicalFee`
- value conservation `input = output + change + fee`
- `pool ≠ zero32`, `deployment_domain ≠ zero32`, withdrawal `destination_token_account ≠ zero32`
- canonical M31 limbs for public digests and asset_id
- `require_selected_spendable` and `compile_forest_from_copies` success.
32-bit unconditional. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AspisRefine.G37
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.payment_relation
open AspisRefine.Semantic AspisRefine.HonestWallet

/-! ### Helper lemmas for `PartialEqArray.eq` and `digest_is_canonical` -/

theorem array32_eq_zero_iff (a : Array U8 32#usize) (b : Bool)
    (h : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a
      (Array.repeat 32#usize 0#u8) = ok b) :
    b = true ↔ a.to_slice = (Array.repeat 32#usize 0#u8).to_slice := by
  let zero := Array.repeat 32#usize 0#u8
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    a.to_slice zero.to_slice (by intro x y; simp)
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a zero =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice zero.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      Array.to_slice, Slice.length]
  rw [← heq] at hs
  simpa [zero, h] using hs

theorem bytes32_ne_zero32_of_eq_false (a : Array U8 32#usize)
    (h : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a
      (Array.repeat 32#usize 0#u8) = ok false) :
    a.val.map byteAbs ≠ HonestWallet.zero32 := by
  have hne : a.to_slice ≠ (Array.repeat 32#usize 0#u8).to_slice := by
    intro heq
    have hb := (array32_eq_zero_iff a false h).mpr heq
    cases hb
  intro hmap
  apply hne
  apply congrArg Array.to_slice
  apply Aeneas.Std.Array.ext
  have hrep : (Array.repeat 32#usize 0#u8).val = List.replicate 32 0#u8 := by
    simp [Array.repeat]
  rw [hrep]
  apply List.ext_getElem
  · rw [a.property, List.length_replicate]; rfl
  · intro i hi1 hi2
    have ha32 : a.val.length = 32 := a.property
    have hi32 : i < 32 := by omega
    have hget := congrArg (fun l : List (Fin 256) => l[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, Option.map_some,
      HonestWallet.zero32, List.getElem?_replicate, hi32, ↓reduceIte] at hget
    have hv : byteAbs (a.val[i]'hi1) = 0 := Option.some.inj hget
    have hv' : (a.val[i]'hi1).val = 0 := congrArg Fin.val hv
    rw [List.getElem_replicate]
    exact UScalar.eq_of_val_eq hv'

theorem digest_is_canonical_true (d : Array aspis_core.field.M31 8#usize)
    (h : digest_is_canonical d = ok true) :
    ∀ x ∈ d.val, CanonM31 x := by
  have hidx : ∀ (i : Usize) (k : Nat) (hik : i.val = k) (hk : k < 8), Array.index_usize d i =
      ok (d.val[k]'(by rw [d.property]; exact hk)) := by
    intro i k hik hk
    unfold Array.index_usize
    simp [d.property, hik, hk]
  unfold digest_is_canonical at h
  have h8 : d.val.length = 8 := d.property
  have hlt : ∀ k (hk : k < 8), (d.val[k]'(by omega)).val < 2147483647 := by
    have h0 : d.val[0]'(by omega) < aspis_core.field.P := by
      rw [hidx 0#usize 0 rfl (by omega), bind_ok] at h
      split at h
      · assumption
      · cases Result.ok_injective h
    rw [hidx 0#usize 0 rfl (by omega), bind_ok, if_pos h0] at h
    have h1 : d.val[1]'(by omega) < aspis_core.field.P := by
      rw [hidx 1#usize 1 rfl (by omega), bind_ok] at h
      split at h
      · assumption
      · cases Result.ok_injective h
    rw [hidx 1#usize 1 rfl (by omega), bind_ok, if_pos h1] at h
    have h2 : d.val[2]'(by omega) < aspis_core.field.P := by
      rw [hidx 2#usize 2 rfl (by omega), bind_ok] at h
      split at h
      · assumption
      · cases Result.ok_injective h
    rw [hidx 2#usize 2 rfl (by omega), bind_ok, if_pos h2] at h
    have h3 : d.val[3]'(by omega) < aspis_core.field.P := by
      rw [hidx 3#usize 3 rfl (by omega), bind_ok] at h
      split at h
      · assumption
      · cases Result.ok_injective h
    rw [hidx 3#usize 3 rfl (by omega), bind_ok, if_pos h3] at h
    have h4 : d.val[4]'(by omega) < aspis_core.field.P := by
      rw [hidx 4#usize 4 rfl (by omega), bind_ok] at h
      split at h
      · assumption
      · cases Result.ok_injective h
    rw [hidx 4#usize 4 rfl (by omega), bind_ok, if_pos h4] at h
    have h5 : d.val[5]'(by omega) < aspis_core.field.P := by
      rw [hidx 5#usize 5 rfl (by omega), bind_ok] at h
      split at h
      · assumption
      · cases Result.ok_injective h
    rw [hidx 5#usize 5 rfl (by omega), bind_ok, if_pos h5] at h
    have h6 : d.val[6]'(by omega) < aspis_core.field.P := by
      rw [hidx 6#usize 6 rfl (by omega), bind_ok] at h
      split at h
      · assumption
      · cases Result.ok_injective h
    rw [hidx 6#usize 6 rfl (by omega), bind_ok, if_pos h6] at h
    rw [hidx 7#usize 7 rfl (by omega), bind_ok] at h
    have h7 : d.val[7]'(by omega) < aspis_core.field.P := of_decide_eq_true (Result.ok_injective h)
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [aspis_core.field.P] using h0
    · simpa [aspis_core.field.P] using h1
    · simpa [aspis_core.field.P] using h2
    · simpa [aspis_core.field.P] using h3
    · simpa [aspis_core.field.P] using h4
    · simpa [aspis_core.field.P] using h5
    · simpa [aspis_core.field.P] using h6
    · simpa [aspis_core.field.P] using h7
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  exact hlt k (by omega)

/-! ### `validate_fee` and `payment_relation.validate_common` -/

theorem validate_fee_facts (amount : U32) (payout : Array U8 32#usize)
    (h : validate_fee amount payout = ok (.Ok ())) :
    amount.val < 2 ^ 30 ∧ CanonicalFee amount payout := by
  unfold validate_fee at h
  have hv : aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT; rfl
  rw [hv, bind_ok] at h
  split at h
  · cases Result.ok_injective h
  · rename_i hge
    have hlt : amount.val < 2 ^ 30 := by
      change ¬ amount.val ≥ 1073741824 at hge
      omega
    dsimp only at h
    obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
    split at h
    · cases Result.ok_injective h
    · rename_i hne
      refine ⟨hlt, ?_⟩
      unfold CanonicalFee
      have hiff := array32_eq_zero_iff payout b hb
      rw [← hiff]
      cases b
      · simp only [Bool.false_eq_true, iff_false]
        intro hz
        simp [hz] at hne
      · simp only [iff_true]
        by_contra hz
        simp [hz] at hne

theorem validate_common_facts (common : CommonPublicV1)
    (h : aspis_statement.pool_v1.payment_relation.validate_common common = ok (.Ok ())) :
    common.pool.val.map byteAbs ≠ HonestWallet.zero32 ∧
    common.deployment_domain.val.map byteAbs ≠ HonestWallet.zero32 ∧
    (∀ x ∈ common.anchor_root.val, CanonM31 x) ∧
    (∀ x ∈ common.nullifier.val, CanonM31 x) ∧
    CanonM31 common.asset_id := by
  unfold aspis_statement.pool_v1.payment_relation.validate_common at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b
  · obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
    cases b1
    · obtain ⟨cap, _, h⟩ := I1.bind_returns _ _ _ h
      split at h
      · cases Result.ok_injective h
      · obtain ⟨b2, hb2, h⟩ := I1.bind_returns _ _ _ h
        cases b2
        · cases Result.ok_injective h
        · obtain ⟨b3, hb3, h⟩ := I1.bind_returns _ _ _ h
          cases b3
          · cases Result.ok_injective h
          · simp only [↓reduceIte] at h
            split at h
            · cases Result.ok_injective h
            · rename_i hltA
              refine ⟨bytes32_ne_zero32_of_eq_false _ hb,
                bytes32_ne_zero32_of_eq_false _ hb1,
                digest_is_canonical_true _ hb2,
                digest_is_canonical_true _ hb3, ?_⟩
              have hltA' : ¬ common.asset_id.val ≥ 2147483647 := by
                simpa [aspis_core.field.P] using hltA
              unfold CanonM31
              show common.asset_id.val < AspisV8R15.ExactTowerBase.P
              change common.asset_id.val < 2147483647
              omega
    · cases Result.ok_injective h
  · cases Result.ok_injective h

theorem validate_transfer_public_facts (p : PoolV1PrivateTransferPublicV1)
    (h : validate_pool_v1_private_transfer_public_v1 p = ok (.Ok ())) :
    p.pool.val.map byteAbs ≠ HonestWallet.zero32 ∧
    p.deployment_domain.val.map byteAbs ≠ HonestWallet.zero32 ∧
    (∀ x ∈ p.nullifier.val, CanonM31 x) ∧
    CanonM31 p.asset_id ∧
    (∀ x ∈ p.recipient_commitment.val, CanonM31 x) ∧
    (∀ x ∈ p.change_commitment.val, CanonM31 x) ∧
    p.fee_amount.val < 2 ^ 30 ∧
    CanonicalFee p.fee_amount p.fee_payout_token_account := by
  unfold validate_pool_v1_private_transfer_public_v1 transfer_common at h
  simp only [bind_ok] at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  rcases r with ⟨⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with ⟨⟩ | e1
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
      cases b
      · cases Result.ok_injective h
      · obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
        cases b1
        · cases Result.ok_injective h
        · obtain ⟨hp, hd, _, hn, ha⟩ := validate_common_facts _ hr
          obtain ⟨hflt, hfee⟩ := validate_fee_facts _ _ hr1
          exact ⟨hp, hd, hn, ha, digest_is_canonical_true _ hb,
            digest_is_canonical_true _ hb1, hflt, hfee⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem validate_withdrawal_public_facts (p : PoolV1WithdrawalPublicV1)
    (h : validate_pool_v1_withdrawal_public_v1 p = ok (.Ok ())) :
    p.pool.val.map byteAbs ≠ HonestWallet.zero32 ∧
    p.deployment_domain.val.map byteAbs ≠ HonestWallet.zero32 ∧
    p.destination_token_account.val.map byteAbs ≠ HonestWallet.zero32 ∧
    0 < p.amount.val ∧ p.amount.val < 2 ^ 30 ∧
    (∀ x ∈ p.nullifier.val, CanonM31 x) ∧
    CanonM31 p.asset_id ∧
    (∀ x ∈ p.change_commitment.val, CanonM31 x) ∧
    p.fee_amount.val < 2 ^ 30 ∧
    CanonicalFee p.fee_amount p.fee_payout_token_account := by
  unfold validate_pool_v1_withdrawal_public_v1 withdrawal_common at h
  simp only [bind_ok] at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  rcases r with ⟨⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with ⟨⟩ | e1
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      split at h
      · cases Result.ok_injective h
      · rename_i hne0
        have hv : aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 := by
          unfold aspis_statement.spend.VALUE_LIMIT; rfl
        rw [hv, bind_ok] at h
        split at h
        · cases Result.ok_injective h
        · rename_i hge
          obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
          cases b
          · obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
            cases b1
            · cases Result.ok_injective h
            · obtain ⟨hp, hd, _, hn, ha⟩ := validate_common_facts _ hr
              obtain ⟨hflt, hfee⟩ := validate_fee_facts _ _ hr1
              have hpos : 0 < p.amount.val := by
                by_contra hz
                apply hne0
                apply UScalar.eq_of_val_eq
                change p.amount.val = 0
                omega
              have hlt : p.amount.val < 2 ^ 30 := by
                change ¬ p.amount.val ≥ 1073741824 at hge
                omega
              exact ⟨hp, hd, bytes32_ne_zero32_of_eq_false _ hb, hpos, hlt,
                hn, ha, digest_is_canonical_true _ hb1, hflt, hfee⟩
          · cases Result.ok_injective h
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

/-! ### `pair_trace.validate_common` -/

theorem pair_trace_validate_common_facts
    (public_pool public_domain : Array U8 32#usize) (anchor_seq : U64)
    (anchor nullifier : Array aspis_core.field.M31 8#usize) (asset : aspis_core.field.M31)
    (input : aspis_statement.pool_v1.pair_trace.PoolV1PairInputNoteWitnessV1)
    (context : PoolV1PaymentRelationContextV1)
    (h : aspis_statement.pool_v1.pair_trace.validate_common
      public_pool public_domain anchor_seq anchor nullifier asset input context = ok (.Ok ())) :
    0 < input.value.val ∧ input.value.val < 2 ^ 30 ∧
    aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable
      input.pair_leaf input.selected_second = ok (.Ok ()) := by
  unfold aspis_statement.pool_v1.pair_trace.validate_common at h
  obtain ⟨b, _, h⟩ := I1.bind_returns _ _ _ h; cases b; swap; · cases Result.ok_injective h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b1, _, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h; · cases Result.ok_injective h
  obtain ⟨b2, _, h⟩ := I1.bind_returns _ _ _ h; cases b2; swap; · cases Result.ok_injective h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b3, _, h⟩ := I1.bind_returns _ _ _ h; cases b3; swap; · cases Result.ok_injective h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b4, _, h⟩ := I1.bind_returns _ _ _ h; cases b4; swap; · cases Result.ok_injective h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b5, _, h⟩ := I1.bind_returns _ _ _ h; cases b5; · cases Result.ok_injective h
  simp only [↓reduceIte] at h
  obtain ⟨b6, _, h⟩ := I1.bind_returns _ _ _ h; cases b6; · cases Result.ok_injective h
  simp only [lift, bind_ok, ↓reduceIte] at h
  obtain ⟨i, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨b7, _⟩, _, h⟩ := I1.bind_returns _ _ _ h
  cases b7; swap; · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  · rename_i hne0
    have hv : aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 := by
      unfold aspis_statement.spend.VALUE_LIMIT; rfl
    rw [hv, bind_ok] at h
    split at h
    · cases Result.ok_injective h
    · rename_i hge
      split at h
      · cases Result.ok_injective h
      · rename_i hidx
        obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
        rcases r with ⟨⟩ | e
        · refine ⟨?_, ?_, hr⟩
          · by_contra hz
            apply hne0; apply UScalar.eq_of_val_eq; change input.value.val = 0; omega
          · change ¬ input.value.val ≥ 1073741824 at hge; omega
        · unfold core.result.Result.map_err at h
          obtain ⟨e', _, h⟩ := I1.bind_returns _ _ _ h
          cases Result.ok_injective h

/-! ### Top-level compile entry extraction (transfer + withdrawal) -/

theorem compile_transfer_checks (p : PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    0 < w.input.pair.value.val ∧ w.input.pair.value.val < 2 ^ 30 ∧
    0 < w.recipient.value.val ∧ w.recipient.value.val < 2 ^ 30 ∧
    w.change.value.val < 2 ^ 30 ∧
    p.fee_amount.val < 2 ^ 30 ∧
    CanonicalFee p.fee_amount p.fee_payout_token_account ∧
    w.input.pair.value.val = w.recipient.value.val + w.change.value.val + p.fee_amount.val ∧
    p.pool.val.map byteAbs ≠ HonestWallet.zero32 ∧
    p.deployment_domain.val.map byteAbs ≠ HonestWallet.zero32 ∧
    (∀ x ∈ p.nullifier.val, CanonM31 x) ∧
    CanonM31 p.asset_id ∧
    (∀ x ∈ p.recipient_commitment.val, CanonM31 x) ∧
    (∀ x ∈ p.change_commitment.val, CanonM31 x) ∧
    aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable
      w.input.pair.pair_leaf w.input.pair.selected_second = ok (.Ok ()) ∧
    forest_witness_canonical w.input (some w.recipient) w.change s p.asset_id = ok (.Ok ()) ∧
    ∃ lane_anchor,
      compile_forest_from_copies w.input w.recipient.value (some w.recipient) w.change
        { anchor := p.anchor_root, nullifier := p.nullifier,
          recipient_commitment := some p.recipient_commitment,
          change_commitment := p.change_commitment, asset := p.asset_id }
        lane_anchor s = ok (.Ok c) := by
  have hcons := I1.transfer_value_conservation22 p w ctx s c h
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  obtain ⟨r0, hr0, h⟩ := I1.bind_returns _ _ _ h
  rcases r0 with ⟨⟩ | e0
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with lane_anchor | e1
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
      rcases r2 with ⟨⟩ | e2
      · simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        obtain ⟨pvprcv, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨r4, hr4, h⟩ := I1.bind_returns _ _ _ h
        rcases r4 with ⟨⟩ | e4
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨b, _, h⟩ := I1.bind_returns _ _ _ h; cases b; swap; · cases Result.ok_injective h
          obtain ⟨b1, _, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨o1, _, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨fs, _, h⟩ := I1.bind_returns _ _ _ h
          split at h; · cases Result.ok_injective h
          rename_i hrec0
          have hv : aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 := by
            unfold aspis_statement.spend.VALUE_LIMIT; rfl
          rw [hv, bind_ok] at h
          split at h; · cases Result.ok_injective h
          rename_i hreclt
          split at h; · cases Result.ok_injective h
          rename_i hchglt
          rcases fs with _ | total
          · simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq,
              reduceCtorEq] at h
          simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
          split at h; · simp only [Result.ok.injEq, reduceCtorEq] at h
          obtain ⟨hp, hd, hn, ha, hrc, hcc, hflt, hfee⟩ := validate_transfer_public_facts _ hr2
          obtain ⟨hin0, hinlt, hspend⟩ := pair_trace_validate_common_facts _ _ _ _ _ _ _ _ hr4
          have hrecpos : 0 < w.recipient.value.val := by
            by_contra hz
            apply hrec0; apply UScalar.eq_of_val_eq; change w.recipient.value.val = 0; omega
          have hreclt' : w.recipient.value.val < 2 ^ 30 := by
            change ¬ w.recipient.value.val ≥ 1073741824 at hreclt; omega
          have hchglt' : w.change.value.val < 2 ^ 30 := by
            change ¬ w.change.value.val ≥ 1073741824 at hchglt; omega
          exact ⟨hin0, hinlt, hrecpos, hreclt', hchglt', hflt, hfee, hcons.2.2.2.1.symm,
            hp, hd, hn, ha, hrc, hcc, hspend, hr0, lane_anchor, h⟩
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      · obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
        unfold core.result.Result.map_err at hr3
        obtain ⟨mapped, _, hr3⟩ := I1.bind_returns _ _ _ hr3
        have hr3' : r3 = core.result.Result.Err mapped := (Result.ok_injective hr3).symm
        subst hr3'
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem compile_withdrawal_checks (p : PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    0 < w.input.pair.value.val ∧ w.input.pair.value.val < 2 ^ 30 ∧
    0 < p.amount.val ∧ p.amount.val < 2 ^ 30 ∧
    w.change.value.val < 2 ^ 30 ∧
    p.fee_amount.val < 2 ^ 30 ∧
    CanonicalFee p.fee_amount p.fee_payout_token_account ∧
    w.input.pair.value.val = p.amount.val + w.change.value.val + p.fee_amount.val ∧
    p.pool.val.map byteAbs ≠ HonestWallet.zero32 ∧
    p.deployment_domain.val.map byteAbs ≠ HonestWallet.zero32 ∧
    p.destination_token_account.val.map byteAbs ≠ HonestWallet.zero32 ∧
    (∀ x ∈ p.nullifier.val, CanonM31 x) ∧
    CanonM31 p.asset_id ∧
    (∀ x ∈ p.change_commitment.val, CanonM31 x) ∧
    aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable
      w.input.pair.pair_leaf w.input.pair.selected_second = ok (.Ok ()) ∧
    forest_witness_canonical w.input none w.change s p.asset_id = ok (.Ok ()) ∧
    ∃ lane_anchor,
      compile_forest_from_copies w.input p.amount none w.change
        { anchor := p.anchor_root, nullifier := p.nullifier,
          recipient_commitment := none,
          change_commitment := p.change_commitment, asset := p.asset_id }
        lane_anchor s = ok (.Ok c) := by
  have hcons := I1.withdrawal_value_conservation22 p w ctx s c h
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  obtain ⟨r0, hr0, h⟩ := I1.bind_returns _ _ _ h
  rcases r0 with ⟨⟩ | e0
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with lane_anchor | e1
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
      rcases r2 with ⟨⟩ | e2
      · simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        obtain ⟨pvprcv, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨r4, hr4, h⟩ := I1.bind_returns _ _ _ h
        rcases r4 with ⟨⟩ | e4
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨b, _, h⟩ := I1.bind_returns _ _ _ h; cases b; swap; · cases Result.ok_injective h
          obtain ⟨b1, _, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨o1, _, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨fs, _, h⟩ := I1.bind_returns _ _ _ h
          have hv : aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 := by
            unfold aspis_statement.spend.VALUE_LIMIT; rfl
          rw [hv, bind_ok] at h
          split at h; · cases Result.ok_injective h
          rename_i hchglt
          rcases fs with _ | total
          · simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq,
              reduceCtorEq] at h
          simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
          split at h; · simp only [Result.ok.injEq, reduceCtorEq] at h
          obtain ⟨hp, hd, hdest, hamt0, hamtlt, hn, ha, hcc, hflt, hfee⟩ :=
            validate_withdrawal_public_facts _ hr2
          obtain ⟨hin0, hinlt, hspend⟩ := pair_trace_validate_common_facts _ _ _ _ _ _ _ _ hr4
          have hchglt' : w.change.value.val < 2 ^ 30 := by
            change ¬ w.change.value.val ≥ 1073741824 at hchglt; omega
          exact ⟨hin0, hinlt, hamt0, hamtlt, hchglt', hflt, hfee, hcons.2.2.2.1.symm,
            hp, hd, hdest, hn, ha, hcc, hspend, hr0, lane_anchor, h⟩
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      · obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
        unfold core.result.Result.map_err at hr3
        obtain ⟨mapped, _, hr3⟩ := I1.bind_returns _ _ _ hr3
        have hr3' : r3 = core.result.Result.Err mapped := (Result.ok_injective hr3).symm
        subst hr3'
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

#print axioms compile_transfer_checks
#print axioms compile_withdrawal_checks

end AspisRefine.G37
