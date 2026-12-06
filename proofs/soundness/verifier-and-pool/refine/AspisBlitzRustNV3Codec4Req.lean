import AspisBlitzRustNV3Codec3Withdraw

/-! Codec 5 (JOB nonvac2): `decode_pool_v1_withdrawal_public_v1` and
`decode_pool_v1_pair_forest_terminal_request_v1` on abstract `d : HonestSpend.Data`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std AspisX1
open AspisRefine AspisRefine.Semantic
open aspis_statement.atomic_statement
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.format
attribute [local instance] Classical.propDecidable

private theorem try_from_shared_self {N : Usize} (a : Array U8 N) :
    core.array.TryFromSharedArraySlice.try_from N (Array.to_slice a) = .ok (.Ok a) := by
  simp [core.array.TryFromSharedArraySlice.try_from, Array.to_slice]

private theorem byte_slice_ne_self_nv (a : Slice U8) :
    core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a a = .ok false := by
  change (do let eq ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a a
             Result.ok (!eq)) = .ok false
  rw [byte_slice_eq_nv a a]
  simp [bind_tc_eq]

private theorem byte_slice_ne_trait_self_nv (a : Slice U8) :
    core.cmp.PartialEq.ne.trait_default
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a a = .ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Slice.Insts.CoreCmpPartialEqSlice, byte_slice_eq_nv, bind_tc_eq]

private theorem list_drop_append_left {α : Type} (a b : List α) (n : Nat) (h : a.length = n) :
    (a ++ b).drop n = b := by
  rw [← h, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

private theorem slice_range_from_slice (s : Slice U8) (a : Usize) (r : Slice U8)
    (hle : a.val ≤ s.val.length) (hval : s.val.drop a.val = r.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
      { start := a } = .ok r := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Slice.length, hle, ↓reduceIte]
  apply congrArg Result.ok
  rw [Slice.eq_iff]
  simp only [Slice.from_val, Slice.drop]
  exact hval

private theorem arr_index_range_to {M : Usize} (arr : Array U8 M) (e : Usize) (r : Array U8 e)
    (hle : e.val ≤ M.val) (hval : arr.val.take e.val = r.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
      arr { «end» := e } = .ok (Array.to_slice r) := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Array.to_slice, Slice.from_val, Slice.length, arr_val_len, hle, ↓reduceIte]
  apply congrArg Result.ok
  rw [Slice.eq_iff]
  simpa only [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero] using hval

private theorem arr_index_range {M N : Usize} (arr : Array U8 M) (a b : Usize) (r : Array U8 N)
    (hab : a.val ≤ b.val) (hbl : b.val ≤ M.val) (hval : arr.val.slice a.val b.val = r.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
      arr { start := a, «end» := b } = .ok (Array.to_slice r) := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Array.to_slice, Slice.from_val, Slice.length, arr_val_len, UScalar.le_equiv,
    hab, hbl, and_self, ↓reduceIte]
  apply congrArg Result.ok
  rw [Slice.eq_iff]
  simpa only [Slice.from_val] using hval

private theorem arr_index_range_from {M N : Usize} (arr : Array U8 M) (a : Usize) (r : Array U8 N)
    (hle : a.val ≤ M.val) (hval : arr.val.drop a.val = r.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U8))
      arr { start := a } = .ok (Array.to_slice r) := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.from_val, Slice.length, arr_val_len, hle, ↓reduceIte]
  apply congrArg Result.ok
  rw [Slice.eq_iff]
  simp only [Slice.from_val, Slice.drop]
  exact hval

private theorem arr_index_usize_nv {M : Usize} (arr : Array U8 M) (i : Usize) (b : U8)
    (hget : arr.val[i.val]? = some b) :
    Array.index_usize arr i = .ok b := by
  have hlt : i.val < arr.val.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
    cases hget
  obtain ⟨x, hx, hp⟩ := spec_res_nv (Array.index_usize_spec arr i (by simpa [Array.length] using hlt))
  rw [hx]
  have h1 : arr.val[i.val]? = some arr.val[i.val] := List.getElem?_eq_getElem hlt
  have h2 : arr.val[i.val] = b := Option.some.inj (h1.symm.trans hget)
  rw [hp, h2]

/-! ### 284-byte withdrawal payment wire -/

def nvWithdrawalRaw (d : HonestSpend.Data) : List U8 :=
  POOL_V1_WITHDRAWAL_STATEMENT_MAGIC.val ++
  ([POOL_V1_PAYMENT_STATEMENT_VERSION, 2#u8, POOL_V1_DIGEST_ENCODING_VERSION, 0#u8] ++
  ((bytes32Of d.pool).val ++
  ((bytes32Of d.domain).val ++
  ((core.num.U64.to_le_bytes 0#u64).val ++
  ((nvDigestBytes (digestOf (HonestSpend.statement d).anchor)).val ++
  ((nvDigestBytes (digestOf (HonestSpend.statement d).nullifier)).val ++
  ((core.num.U32.to_le_bytes (m31Of d.asset)).val ++
  ((core.num.U32.to_le_bytes 1#u32).val ++
  ((bytes32Of d.destination).val ++
  ((nvDigestBytes (digestOf (HonestSpend.change d))).val ++
  ((core.num.U32.to_le_bytes 0#u32).val ++
  ((Array.repeat 32#usize 0#u8).val ++
  (Array.repeat 32#usize 0#u8).val))))))))))))

theorem nvWithdrawalRaw_len (d : HonestSpend.Data) : (nvWithdrawalRaw d).length = 284 := by
  simp only [nvWithdrawalRaw, List.length_append, List.length_cons, List.length_nil, arr_val_len]
  rfl

def nvWithdrawalArr (d : HonestSpend.Data) : Array U8 284#usize :=
  Array.from (nvWithdrawalRaw d) (by rw [nvWithdrawalRaw_len]; rfl)

theorem nv_decode_withdrawal_public_v1 (d : HonestSpend.Data)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hdest : (bytes32Of d.destination).val ≠ List.replicate 32 0#u8) :
    decode_pool_v1_withdrawal_public_v1 (Array.to_slice (nvWithdrawalArr d)) =
      .ok (.Ok (nvWithdrawalPub d)) := by
  set arr := nvWithdrawalArr d
  have hval : arr.val = nvWithdrawalRaw d := Array.from_val _ _
  have h_magic := arr_index_range_to arr 4#usize POOL_V1_WITHDRAWAL_STATEMENT_MAGIC (by decide)
    (by rw [hval, nvWithdrawalRaw]; exact list_take_append_left _ _ _ (arr_val_len _))
  have h_magic_self := arr_index_range arr 0#usize 4#usize POOL_V1_WITHDRAWAL_STATEMENT_MAGIC
    (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw]; simp only [List.slice, List.drop_zero, Nat.sub_zero]
        exact list_take_append_left _ _ _ (arr_val_len _))
  have h_m4 : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
      POOL_V1_WITHDRAWAL_STATEMENT_MAGIC { start := 0#usize, «end» := 4#usize } =
      .ok (Array.to_slice POOL_V1_WITHDRAWAL_STATEMENT_MAGIC) :=
    arr_index_range POOL_V1_WITHDRAWAL_STATEMENT_MAGIC 0#usize 4#usize
      POOL_V1_WITHDRAWAL_STATEMENT_MAGIC (by decide) (by decide)
      (by simp [List.slice, arr_val_len])
  have h_i4 : Array.index_usize arr 4#usize = .ok POOL_V1_PAYMENT_STATEMENT_VERSION := by
    apply arr_index_usize_nv; rw [hval, nvWithdrawalRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len])]; simp [arr_val_len]
  have h_i5 : Array.index_usize arr 5#usize = .ok 2#u8 := by
    apply arr_index_usize_nv; rw [hval, nvWithdrawalRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i6 : Array.index_usize arr 6#usize = .ok POOL_V1_DIGEST_ENCODING_VERSION := by
    apply arr_index_usize_nv; rw [hval, nvWithdrawalRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i7 : Array.index_usize arr 7#usize = .ok 0#u8 := by
    apply arr_index_usize_nv; rw [hval, nvWithdrawalRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_pool := arr_index_range arr 8#usize 40#usize (bytes32Of d.pool) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc]
        exact list_slice_mid _ (bytes32Of d.pool).val _ 8 40 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_dom := arr_index_range arr 40#usize 72#usize (bytes32Of d.domain) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc, ← List.append_assoc]
        exact list_slice_mid _ (bytes32Of d.domain).val _ 40 72 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_seq := arr_index_range arr 72#usize 80#usize (core.num.U64.to_le_bytes 0#u64) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
        exact list_slice_mid _ (core.num.U64.to_le_bytes 0#u64).val _ 72 80
          (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_anc := arr_index_range arr 80#usize 112#usize
    (nvDigestBytes (digestOf (HonestSpend.statement d).anchor)) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc]
        exact list_slice_mid _ _ _ 80 112 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_nul := arr_index_range arr 112#usize 144#usize
    (nvDigestBytes (digestOf (HonestSpend.statement d).nullifier)) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc, ← List.append_assoc]
        exact list_slice_mid _ _ _ 112 144 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_asset := arr_index_range arr 144#usize 148#usize
    (core.num.U32.to_le_bytes (m31Of d.asset)) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
        exact list_slice_mid _ _ _ 144 148 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_amt := arr_index_range arr 148#usize 152#usize
    (core.num.U32.to_le_bytes 1#u32) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
        exact list_slice_mid _ _ _ 148 152 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_dest := arr_index_range arr 152#usize 184#usize (bytes32Of d.destination) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc]
        exact list_slice_mid _ _ _ 152 184 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_chg := arr_index_range arr 184#usize 216#usize
    (nvDigestBytes (digestOf (HonestSpend.change d))) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc, ← List.append_assoc]
        exact list_slice_mid _ _ _ 184 216 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_fee := arr_index_range arr 216#usize 220#usize
    (core.num.U32.to_le_bytes 0#u32) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
        exact list_slice_mid _ _ _ 216 220 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_pay := arr_index_range arr 220#usize 252#usize
    (Array.repeat 32#usize 0#u8) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
        exact list_slice_mid _ _ _ 220 252 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_del := arr_index_range_from arr 252#usize (Array.repeat 32#usize 0#u8) (by decide)
    (by rw [hval, nvWithdrawalRaw]
        have hdrop : ∀ (pre suf : List U8), pre.length = 252 → (pre ++ suf).drop 252 = suf := by
          intro pre suf hp; rw [← hp, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
        have hassoc : nvWithdrawalRaw d =
            ((((((((((POOL_V1_WITHDRAWAL_STATEMENT_MAGIC.val ++
            [POOL_V1_PAYMENT_STATEMENT_VERSION, 2#u8, POOL_V1_DIGEST_ENCODING_VERSION, 0#u8]) ++
            (bytes32Of d.pool).val) ++ (bytes32Of d.domain).val) ++
            (core.num.U64.to_le_bytes 0#u64).val) ++
            (nvDigestBytes (digestOf (HonestSpend.statement d).anchor)).val) ++
            (nvDigestBytes (digestOf (HonestSpend.statement d).nullifier)).val) ++
            (core.num.U32.to_le_bytes (m31Of d.asset)).val) ++
            (core.num.U32.to_le_bytes 1#u32).val) ++ (bytes32Of d.destination).val) ++
            (nvDigestBytes (digestOf (HonestSpend.change d))).val ++
            (core.num.U32.to_le_bytes 0#u32).val ++ (Array.repeat 32#usize 0#u8).val) ++
            (Array.repeat 32#usize 0#u8).val := by simp [nvWithdrawalRaw, List.append_assoc]
        rw [← nvWithdrawalRaw, hassoc]
        exact hdrop _ _ (by simp [arr_val_len]))
  have h_del2 := arr_index_range arr 252#usize 284#usize (Array.repeat 32#usize 0#u8) (by decide) (by decide)
    (by rw [hval, nvWithdrawalRaw]
        have hassoc : nvWithdrawalRaw d =
            ((((((((((POOL_V1_WITHDRAWAL_STATEMENT_MAGIC.val ++
            [POOL_V1_PAYMENT_STATEMENT_VERSION, 2#u8, POOL_V1_DIGEST_ENCODING_VERSION, 0#u8]) ++
            (bytes32Of d.pool).val) ++ (bytes32Of d.domain).val) ++
            (core.num.U64.to_le_bytes 0#u64).val) ++
            (nvDigestBytes (digestOf (HonestSpend.statement d).anchor)).val) ++
            (nvDigestBytes (digestOf (HonestSpend.statement d).nullifier)).val) ++
            (core.num.U32.to_le_bytes (m31Of d.asset)).val) ++
            (core.num.U32.to_le_bytes 1#u32).val) ++ (bytes32Of d.destination).val) ++
            (nvDigestBytes (digestOf (HonestSpend.change d))).val ++
            (core.num.U32.to_le_bytes 0#u32).val ++ (Array.repeat 32#usize 0#u8).val) ++
            ((Array.repeat 32#usize 0#u8).val ++ []) := by simp [nvWithdrawalRaw, List.append_assoc]
        rw [← nvWithdrawalRaw, hassoc]
        exact list_slice_mid _ (Array.repeat 32#usize 0#u8).val [] 252 284
          (by simp [arr_val_len]) (by simp [arr_val_len]))
  have hasset_not_ge : ¬ (m31Of d.asset ≥ aspis_core.field.P) := by
    have hlt := nv_m31_lt_P (m31Of d.asset) (m31Of_canon d.asset)
    simp only [ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv] at hlt ⊢; omega
  have hv_w := nv_validate_withdrawal_ok d hpool hdom hdest
  have hv_c : validate_common {
      pool := bytes32Of d.pool, deployment_domain := bytes32Of d.domain,
      anchor_sequence := 0#u64, anchor_root := digestOf (HonestSpend.statement d).anchor,
      nullifier := digestOf (HonestSpend.statement d).nullifier, asset_id := m31Of d.asset } =
      .ok (.Ok ()) := by
    have hcap_val : aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY = .ok 1048576#u64 := by
      unfold aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY
        aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH; rfl
    have hcap : ¬ (0#u64 > 1048576#u64) := by decide
    unfold validate_common
    simp only [byte_array_eq_zero_false_nv _ hpool, byte_array_eq_zero_false_nv _ hdom,
      nv_payment_digest_is_canonical _ (digestOf_mem_canon _),
      hasset_not_ge, hcap_val, hcap, bind_ok, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  have htag2 : (2#u8 != BitVec.zeroExtend UScalarTy.U8.numBits
      (read_discriminant
        aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal).bv#uscalar) =
      false := by decide
  have hv_w' : validate_pool_v1_withdrawal_public_v1 {
      pool := bytes32Of d.pool, deployment_domain := bytes32Of d.domain,
      anchor_sequence := 0#u64, anchor_root := digestOf (HonestSpend.statement d).anchor,
      nullifier := digestOf (HonestSpend.statement d).nullifier, asset_id := m31Of d.asset,
      amount := 1#u32, destination_token_account := bytes32Of d.destination,
      change_commitment := digestOf (HonestSpend.change d), fee_amount := 0#u32,
      fee_payout_token_account := Array.repeat 32#usize 0#u8,
      delivery_digest := Array.repeat 32#usize 0#u8 } = .ok (.Ok ()) := hv_w
  unfold decode_pool_v1_withdrawal_public_v1
  simp only [POOL_V1_PAYMENT_STATEMENT_BYTES, try_from_shared_self, bind_ok,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    require_header, decode_common,
    POOL_OFFSET, DEPLOYMENT_DOMAIN_OFFSET, ANCHOR_SEQUENCE_OFFSET, ANCHOR_ROOT_OFFSET,
    NULLIFIER_OFFSET, ASSET_ID_OFFSET, AMOUNT_OR_RESERVED_OFFSET,
    FIRST_OUTPUT_OR_DESTINATION_OFFSET, SECOND_OUTPUT_OFFSET,
    FEE_AMOUNT_OFFSET, FEE_PAYOUT_OFFSET, DELIVERY_DIGEST_OFFSET,
    h_magic, h_m4, byte_slice_ne_self_nv, byte_slice_ne_trait_self_nv,
    h_i4, h_i5, h_i6, h_i7, htag2,
    UScalar.cast, aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    h_pool, h_dom, h_seq, h_anc, h_nul, h_asset, h_amt, h_dest, h_chg, h_fee, h_pay, h_del, h_del2,
    copy_array_self_arr, unwrap_fixed_slice,
    nv_u32_bytes_roundtrip, nv_u64_bytes_roundtrip,
    nv_decode_digest_canonical _ (digestOf_mem_canon _),
    hasset_not_ge, hv_c, hv_w',
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift,
    nvWithdrawalPub]

/-! ### Codec 5: 388-byte terminal request wire (`decode_pool_v1_pair_forest_terminal_request_v1`) -/

def nvRequestTail (d : HonestSpend.Data) (vp vr poolId : Array U8 32#usize) : List U8 :=
  [POOL_V1_PAIR_FOREST_TERMINAL_VERSION, 2#u8, POOL_V1_DIGEST_ENCODING_VERSION, 0#u8] ++
  (vp.val ++ (vr.val ++ (poolId.val ++ nvWithdrawalRaw d)))

theorem nvRequestTail_len (d : HonestSpend.Data) (vp vr poolId : Array U8 32#usize) :
    (nvRequestTail d vp vr poolId).length = 384 := by
  simp only [nvRequestTail, List.length_append, List.length_cons, List.length_nil,
    arr_val_len, nvWithdrawalRaw_len]
  rfl

def nvRequestSlice (d : HonestSpend.Data) (vp vr poolId : Array U8 32#usize) : Slice U8 :=
  Slice.from (POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC.val ++ nvRequestTail d vp vr poolId) (by
    rw [List.length_append, arr_val_len, nvRequestTail_len]; scalar_tac)

private theorem usize_mul_res_nv (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = .ok z := by
  change UScalar.mul x y = _
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1

private theorem nv_request_bytes_eq :
    POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES = .ok 388#usize := by
  rw [POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES]
  rw [usize_mul_res_nv 3#usize 32#usize 96#usize (by decide)]
  simp only [bind_ok]
  rw [AspisRefine.Parser.usize_add_result 8#usize 96#usize 104#usize (by decide)]
  simp only [bind_ok, POOL_V1_PAYMENT_STATEMENT_BYTES]
  exact AspisRefine.Parser.usize_add_result 104#usize 284#usize 388#usize (by decide)

theorem nv_decode_request_v1
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (d : HonestSpend.Data) (vp vr poolId : Array U8 32#usize)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hdest : (bytes32Of d.destination).val ≠ List.replicate 32 0#u8)
    (hvp : vp.val ≠ List.replicate 32 0#u8)
    (hvr : vr.val ≠ List.replicate 32 0#u8)
    (hpid : poolId.val ≠ List.replicate 32 0#u8) :
    decode_pool_v1_pair_forest_terminal_request_v1 (nvRequestSlice d vp vr poolId) =
      .ok (.Ok {
        verifier_profile := vp
        verifier_release := vr
        pool_program := poolId
        «public» := .Withdrawal (nvWithdrawalPub d) }) := by
  set s := nvRequestSlice d vp vr poolId
  have hsval : s.val = POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC.val ++ nvRequestTail d vp vr poolId :=
    Slice.from_val _ _
  have hslen : s.val.length = 388 := by
    rw [hsval, List.length_append, arr_val_len, nvRequestTail_len]; rfl
  have hlen : Slice.len s = 388#usize := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using hslen
  have h_magic := slice_range_to_arr s 4#usize POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC
    (by rw [hslen]; decide)
    (by rw [hsval]; exact list_take_append_left _ _ _ (arr_val_len _))
  have h_i4 : Slice.index_usize s 4#usize = .ok POOL_V1_PAIR_FOREST_TERMINAL_VERSION := by
    apply slice_index_usize_nv; rw [hsval, nvRequestTail]
    rw [List.getElem?_append_right (by rw [arr_val_len])]; simp [arr_val_len]
  have h_i5 : Slice.index_usize s 5#usize = .ok 2#u8 := by
    apply slice_index_usize_nv; rw [hsval, nvRequestTail]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i6 : Slice.index_usize s 6#usize = .ok POOL_V1_DIGEST_ENCODING_VERSION := by
    apply slice_index_usize_nv; rw [hsval, nvRequestTail]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i7 : Slice.index_usize s 7#usize = .ok 0#u8 := by
    apply slice_index_usize_nv; rw [hsval, nvRequestTail]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_vp := slice_range_arr s 8#usize 40#usize vp (by decide) (by rw [hslen]; decide)
    (by rw [hsval, nvRequestTail, ← List.append_assoc]
        exact list_slice_mid _ vp.val _ 8 40 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_vr := slice_range_arr s 40#usize 72#usize vr (by decide) (by rw [hslen]; decide)
    (by rw [hsval, nvRequestTail, ← List.append_assoc, ← List.append_assoc]
        exact list_slice_mid _ vr.val _ 40 72 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_pid := slice_range_arr s 72#usize 104#usize poolId (by decide) (by rw [hslen]; decide)
    (by rw [hsval, nvRequestTail, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
        exact list_slice_mid _ poolId.val _ 72 104 (by simp [arr_val_len]) (by simp [arr_val_len]))
  have h_pay := slice_range_from_slice s 104#usize (Array.to_slice (nvWithdrawalArr d))
    (by rw [hslen]; decide)
    (by rw [hsval, nvRequestTail, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc]
        have hd := list_drop_append_left
          ((((POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC.val ++
            [POOL_V1_PAIR_FOREST_TERMINAL_VERSION, 2#u8, POOL_V1_DIGEST_ENCODING_VERSION, 0#u8]) ++
            vp.val) ++ vr.val) ++ poolId.val)
          (nvWithdrawalRaw d) (104#usize).val (by simp [arr_val_len])
        rw [hd]
        simp [Array.to_slice, nvWithdrawalArr])
  have hkind : transition_kind 2#u8 =
      .ok (.Ok aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal) := by
    have h1 : UScalar.cast .U8 (U8.wrapping_add 1#u8 0#u8) = 1#u8 := by
      unfold UScalar.cast U8.wrapping_add; decide
    have h2 : UScalar.cast .U8 (U8.wrapping_add 2#u8 0#u8) = 2#u8 := by
      unfold UScalar.cast U8.wrapping_add; decide
    simp only [transition_kind, Aeneas.Std.lift, bind_ok, h1, h2]
    simp
  unfold decode_pool_v1_pair_forest_terminal_request_v1
  rw [nv_request_bytes_eq]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    h_magic, bind_ok, slice_ne_self_arr ContractNe,
    h_i4, h_i5, h_i6, h_i7, hkind,
    REQUEST_PROFILE_OFFSET, REQUEST_RELEASE_OFFSET, REQUEST_POOL_PROGRAM_OFFSET,
    REQUEST_PAYMENT_OFFSET,
    h_vp, h_vr, h_pid, h_pay,
    nv_decode_withdrawal_public_v1 d hpool hdom hdest,
    copy_array_self_arr,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    byte_array_eq_zero_false_nv vp hvp,
    byte_array_eq_zero_false_nv vr hvr,
    byte_array_eq_zero_false_nv poolId hpid]

#check @nv_decode_withdrawal_public_v1
#check @nv_decode_request_v1
#print axioms nv_decode_withdrawal_public_v1
#print axioms nv_decode_request_v1
end AspisBlitzRustNV
end
