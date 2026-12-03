import AspisBlitzRustNV3Codec3Withdraw

/-! Part 1 (JOB nv3b): `r1_pool_adapter.decode_checkpoint_box` on abstract `d : HonestSpend.Data`.
Also provides reusable zero-scan and zero-lane-sequence helpers for `B2Master`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1
open AspisRefine AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_tree_profile
attribute [local instance] Classical.propDecidable

/-! ### Reusable helpers for account decoders -/

theorem slice_range_from_arr (s : Slice U8) (a : Usize) {N : Usize} (arr : Array U8 N)
    (hal : a.val ≤ s.val.length) (hval : s.val.drop a.val = arr.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
      { start := a } = .ok (Array.to_slice arr) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Slice.length, hal, ↓reduceIte]
  apply congrArg Result.ok
  rw [Slice.eq_iff]
  simpa only [Array.to_slice, Slice.from_val, Slice.drop] using hval

theorem nv_u64_from_le_zero :
    core.num.U64.from_le_bytes (Array.repeat 8#usize 0#u8) = 0#u64 := by
  apply UScalar.val_eq_imp
  change ((BitVec.fromLEBytes
    ((Array.repeat 8#usize 0#u8).val.map U8.bv)).cast (by simp)).toNat = 0
  rw [BitVec.toNat_cast]
  have h : (Array.repeat 8#usize 0#u8).val.map U8.bv = List.replicate 8 (0#8) := by
    simp [Array.repeat]
  rw [h]
  decide

theorem nv_any_nonzero_byte_loop_zero (n i : Usize) (hi : i.val ≤ n.val) :
    any_nonzero_byte_loop (Array.to_slice (Array.repeat n 0#u8)) i = .ok false := by
  have hlen : Slice.len (Array.to_slice (Array.repeat n 0#u8)) = n := by
    apply UScalar.val_eq_imp; simp [Slice.len]
  by_cases hlt : i.val < n.val
  · have hstep : i < n := (UScalar.lt_equiv _ _).mpr hlt
    have hnext : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have hn : n.val < Usize.size := by simpa using n.hSize
      rw [Usize.wrapping_add_val_eq]
      simpa using Nat.mod_eq_of_lt (by omega : i.val + 1 < Usize.size)
    have hidx : Slice.index_usize (Array.to_slice (Array.repeat n 0#u8)) i = .ok 0#u8 := by
      apply slice_index_usize_nv
      simp [-List.reduceReplicate, Array.to_slice, Array.repeat, hlt]
    have hbody : any_nonzero_byte_loop.body (Array.to_slice (Array.repeat n 0#u8)) i =
        .ok (.cont (Usize.wrapping_add i 1#usize)) := by
      unfold any_nonzero_byte_loop.body
      simp only [hlen, hstep, ↓reduceIte, hidx, bind_ok, bne_self_eq_false, Bool.false_eq_true, lift]
    unfold any_nonzero_byte_loop
    rw [loop.eq_1, hbody, bind_ok]
    exact nv_any_nonzero_byte_loop_zero n (Usize.wrapping_add i 1#usize) (by omega)
  · have hnot : ¬ (i < n) := by rw [UScalar.lt_equiv]; omega
    have hbody : any_nonzero_byte_loop.body (Array.to_slice (Array.repeat n 0#u8)) i =
        .ok (.done false) := by
      unfold any_nonzero_byte_loop.body
      simp only [hlen, hnot, ↓reduceIte]
    unfold any_nonzero_byte_loop
    rw [loop.eq_1, hbody, bind_ok]
termination_by n.val - i.val
decreasing_by
  have : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
    have hn : n.val < Usize.size := by simpa using n.hSize
    rw [Usize.wrapping_add_val_eq]
    simpa using Nat.mod_eq_of_lt (by omega : i.val + 1 < Usize.size)
  omega

theorem nv_any_nonzero_byte_zero (n : Usize) :
    any_nonzero_byte (Array.to_slice (Array.repeat n 0#u8)) = .ok false :=
  nv_any_nonzero_byte_loop_zero n 0#usize (Nat.zero_le _)

theorem nv_pair_capacity_val : POOL_V1_PAIR_CAPACITY = .ok 1048576#u64 := by
  unfold POOL_V1_PAIR_CAPACITY POOL_V1_PAIR_TREE_DEPTH
  rfl

theorem nv_any_lane_seq_above_cap_loop_zero (i : Usize) (hi : i.val ≤ 8) :
    any_lane_sequence_above_capacity_loop (Array.repeat 8#usize 0#u64) i = .ok false := by
  by_cases hlt : i.val < 8
  · have hstep : i < 8#usize := (UScalar.lt_equiv _ _).mpr hlt
    have hnext : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have h8 : 8 < Usize.size := by simpa using (8#usize).hSize
      rw [Usize.wrapping_add_val_eq]
      simpa using Nat.mod_eq_of_lt (by omega : i.val + 1 < Usize.size)
    have hidx : Array.index_usize (Array.repeat 8#usize 0#u64) i = .ok 0#u64 := by
      simp [-List.reduceReplicate, Array.index_usize, Array.repeat, hlt]
    have hgt : ¬ (0#u64 > 1048576#u64) := by decide
    have hbody : any_lane_sequence_above_capacity_loop.body (Array.repeat 8#usize 0#u64) i =
        .ok (.cont (Usize.wrapping_add i 1#usize)) := by
      unfold any_lane_sequence_above_capacity_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
      simp only [hstep, ↓reduceIte, hidx, nv_pair_capacity_val, bind_ok, hgt, lift]
    unfold any_lane_sequence_above_capacity_loop
    rw [loop.eq_1, hbody, bind_ok]
    exact nv_any_lane_seq_above_cap_loop_zero (Usize.wrapping_add i 1#usize) (by omega)
  · have hnot : ¬ (i < 8#usize) := by
      rw [UScalar.lt_equiv]; simpa using (show ¬ i.val < 8 by omega)
    have hbody : any_lane_sequence_above_capacity_loop.body (Array.repeat 8#usize 0#u64) i =
        .ok (.done false) := by
      unfold any_lane_sequence_above_capacity_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
      simp only [hnot, ↓reduceIte]
    unfold any_lane_sequence_above_capacity_loop
    rw [loop.eq_1, hbody, bind_ok]
termination_by 8 - i.val
decreasing_by
  have : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
    have h8 : 8 < Usize.size := by simpa using (8#usize).hSize
    rw [Usize.wrapping_add_val_eq]
    simpa using Nat.mod_eq_of_lt (by omega : i.val + 1 < Usize.size)
  omega

theorem nv_any_lane_seq_above_cap_zero :
    any_lane_sequence_above_capacity (Array.repeat 8#usize 0#u64) = .ok false :=
  nv_any_lane_seq_above_cap_loop_zero 0#usize (Nat.zero_le _)

theorem nv_array_update_repeat_zero {N : Usize} (i : Usize) (hi : i.val < N.val) :
    Array.update (Array.repeat N 0#u64) i 0#u64 = .ok (Array.repeat N 0#u64) := by
  simp [Array.update, hi]
  apply Aeneas.Std.Array.ext
  simp [Array.repeat]

private theorem list_slice_sub_replicate {α : Type} (l : List α) (a c : Nat) (x : α)
    (hl : a + 64 ≤ l.length) (hc : c + 8 ≤ 64)
    (hslice : l.slice a (a + 64) = List.replicate 64 x) :
    l.slice (a + c) (a + c + 8) = List.replicate 8 x := by
  have hlen64 : (l.slice a (a + 64)).length = 64 := by rw [hslice]; simp
  apply List.ext_getElem
  · simp [List.slice, List.length_take, List.length_drop]; omega
  · intro k hk hk'
    have hk8 : k < 8 := by simpa using hk'
    have hck : c + k < (l.slice a (a + 64)).length := by omega
    have h1opt : (l.slice a (a + 64))[c + k]? = some x := by
      rw [hslice, List.getElem?_replicate]
      simp [show c + k < 64 by omega]
    rw [List.getElem?_eq_getElem hck] at h1opt
    have h1 : (l.slice a (a + 64))[c + k]'hck = x := Option.some.inj h1opt
    have h2 : (l.slice (a + c) (a + c + 8))[k]'hk = l[a + c + k]'(by omega) := by
      simp [List.slice, Nat.add_assoc]
    have h3 : (l.slice a (a + 64))[c + k]'hck = l[a + c + k]'(by omega) := by
      simp [List.slice, Nat.add_assoc]
    rw [h2, ← h3, h1, List.getElem_replicate]

theorem nv_lane_sequences_at_loop_zero (s : Slice U8) (offset i : Usize)
    (hi : i.val ≤ 8) (hlen : offset.val + 64 ≤ s.val.length)
    (hslice : s.val.slice offset.val (offset.val + 64) = List.replicate 64 0#u8) :
    lane_sequences_at_loop s offset (Array.repeat 8#usize 0#u64) i =
      .ok (Array.repeat 8#usize 0#u64) := by
  have hsmax : s.val.length < Usize.size := by
    have := (Slice.len s).hSize
    simpa [Slice.len, Slice.length] using this
  by_cases hlt : i.val < 8
  · have hstep : i < 8#usize := (UScalar.lt_equiv _ _).mpr hlt
    have hmul : (Usize.wrapping_mul 8#usize i).val = 8 * i.val := by
      rw [Usize.wrapping_mul_val_eq]
      simpa using Nat.mod_eq_of_lt (by omega : 8 * i.val < Usize.size)
    have hstart : (Usize.wrapping_add offset (Usize.wrapping_mul 8#usize i)).val =
        offset.val + 8 * i.val := by
      rw [Usize.wrapping_add_val_eq, hmul]
      simpa using Nat.mod_eq_of_lt (by omega : offset.val + 8 * i.val < Usize.size)
    have hstop : (Usize.wrapping_add (Usize.wrapping_add offset (Usize.wrapping_mul 8#usize i))
        8#usize).val = offset.val + 8 * i.val + 8 := by
      rw [Usize.wrapping_add_val_eq, hstart]
      simpa using Nat.mod_eq_of_lt (by omega : offset.val + 8 * i.val + 8 < Usize.size)
    have hnext : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq]
      simpa using Nat.mod_eq_of_lt (by omega : i.val + 1 < Usize.size)
    have hrng : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := Usize.wrapping_add offset (Usize.wrapping_mul 8#usize i),
          «end» := Usize.wrapping_add (Usize.wrapping_add offset (Usize.wrapping_mul 8#usize i))
            8#usize } = .ok (Array.to_slice (Array.repeat 8#usize 0#u8)) := by
      apply slice_range_arr s _ _ (Array.repeat 8#usize 0#u8)
      · omega
      · omega
      · rw [hstart, hstop, Array.repeat_val]
        exact list_slice_sub_replicate s.val offset.val (8 * i.val) 0#u8 hlen (by omega) hslice
    have hbody : lane_sequences_at_loop.body s offset (Array.repeat 8#usize 0#u64) i =
        .ok (.cont (Array.repeat 8#usize 0#u64, Usize.wrapping_add i 1#usize)) := by
      unfold lane_sequences_at_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
      simp only [hstep, ↓reduceIte, lift, bind_ok, hrng, copy_array_self_arr,
        core.result.Result.unwrap, nv_u64_from_le_zero,
        @nv_array_update_repeat_zero 8#usize i (by simpa using hlt)]
    unfold lane_sequences_at_loop
    rw [loop.eq_1]
    dsimp only
    rw [hbody, bind_ok]
    exact nv_lane_sequences_at_loop_zero s offset (Usize.wrapping_add i 1#usize)
      (by omega) hlen hslice
  · have hnot : ¬ (i < 8#usize) := by
      rw [UScalar.lt_equiv]; simpa using (show ¬ i.val < 8 by omega)
    have hbody : lane_sequences_at_loop.body s offset (Array.repeat 8#usize 0#u64) i =
        .ok (.done (Array.repeat 8#usize 0#u64)) := by
      unfold lane_sequences_at_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
      simp only [hnot, ↓reduceIte]
    unfold lane_sequences_at_loop
    rw [loop.eq_1]
    dsimp only
    rw [hbody, bind_ok]
termination_by 8 - i.val
decreasing_by
  have : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
    have h8 : 8 < Usize.size := by simpa using (8#usize).hSize
    rw [Usize.wrapping_add_val_eq]
    simpa using Nat.mod_eq_of_lt (by omega : i.val + 1 < Usize.size)
  omega

theorem nv_lane_sequences_at_zero (s : Slice U8) (offset : Usize)
    (hlen : offset.val + 64 ≤ s.val.length)
    (hslice : s.val.slice offset.val (offset.val + 64) = List.replicate 64 0#u8) :
    lane_sequences_at s offset = .ok (Array.repeat 8#usize 0#u64) :=
  nv_lane_sequences_at_loop_zero s offset 0#usize (Nat.zero_le _) hlen hslice

theorem nv_shared_array_slice {N : Usize} (a : Array U8 N) :
    core.array.TryFromSharedArraySlice.try_from N (Array.to_slice a) = .ok (.Ok a) := by
  simp [core.array.TryFromSharedArraySlice.try_from, Array.to_slice, Array.eq_iff]

theorem nv_cast8_u8 : UScalar.cast .U8 8#usize = 8#u8 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq]
  decide

theorem nv_cast20_u8 : UScalar.cast .U8 20#usize = 20#u8 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq]
  decide

/-! ### Part 1: `r1_pool_adapter.decode_checkpoint_box` -/

def nvCheckpointRaw (master domain : Array U8 32#usize) (globalRoot : Array U32 8#usize)
    (bCkpt : U8) : List U8 :=
  POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC.val ++
  ([POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION, 8#u8,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, bCkpt] ++
  (master.val ++
  (domain.val ++
  ((core.num.U64.to_le_bytes 0#u64).val ++
  ((nvDigestBytes globalRoot).val ++
  ((Array.repeat 64#usize 0#u8).val ++
  (Array.repeat 16#usize 0#u8).val))))))

theorem nvCheckpointRaw_len (master domain : Array U8 32#usize) (globalRoot : Array U32 8#usize)
    (bCkpt : U8) :
    (nvCheckpointRaw master domain globalRoot bCkpt).length = 192 := by
  simp only [nvCheckpointRaw, List.length_append, List.length_cons, List.length_nil, arr_val_len]
  rfl

def nvCheckpointVec (master domain : Array U8 32#usize) (globalRoot : Array U32 8#usize)
    (bCkpt : U8) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (nvCheckpointRaw master domain globalRoot bCkpt) (by
    rw [nvCheckpointRaw_len]; scalar_tac)

def nvCheckpointOf (d : HonestSpend.Data) (bCkpt : U8) : PoolV1PairForestCheckpointV1 where
  bump := bCkpt
  master := bytes32Of d.pool
  deployment_domain := bytes32Of d.domain
  checkpoint_sequence := 0#u64
  global_root := digestOf (HonestSpend.statement d).anchor
  lane_sequences := Array.repeat 8#usize 0#u64

theorem nv_decode_checkpoint_v1_gen
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (master domain : Array U8 32#usize) (globalRoot : Array U32 8#usize) (bCkpt : U8)
    (hm : master.val ≠ List.replicate 32 0#u8)
    (hd : domain.val ≠ List.replicate 32 0#u8)
    (hroot : ∀ x ∈ globalRoot.val, CanonM31 x) :
    decode_pool_v1_pair_forest_checkpoint_v1
      (alloc.vec.Vec.deref (nvCheckpointVec master domain globalRoot bCkpt)) =
      .ok (.Ok {
        bump := bCkpt
        master := master
        deployment_domain := domain
        checkpoint_sequence := 0#u64
        global_root := globalRoot
        lane_sequences := Array.repeat 8#usize 0#u64 }) := by
  set s := alloc.vec.Vec.deref (nvCheckpointVec master domain globalRoot bCkpt)
  have hsval : s.val = nvCheckpointRaw master domain globalRoot bCkpt := by
    rw [vec_deref_val_nv, nvCheckpointVec, alloc.vec.Vec.from_val]
  have hslen : s.val.length = 192 := by rw [hsval, nvCheckpointRaw_len]
  have hlen : Slice.len s = 192#usize := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using hslen
  have h_magic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC) := by
    apply slice_range_to_arr s 4#usize POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC (by rw [hslen]; decide)
    rw [hsval, nvCheckpointRaw]
    exact list_take_append_left _ _ _ (arr_val_len _)
  have h_i4 : Slice.index_usize s 4#usize = .ok POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION := by
    apply slice_index_usize_nv s 4#usize; rw [hsval, nvCheckpointRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len])]; simp [arr_val_len]
  have h_i5 : Slice.index_usize s 5#usize = .ok 8#u8 := by
    apply slice_index_usize_nv s 5#usize; rw [hsval, nvCheckpointRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i6 : Slice.index_usize s 6#usize =
      .ok aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION := by
    apply slice_index_usize_nv s 6#usize; rw [hsval, nvCheckpointRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i7 : Slice.index_usize s 7#usize = .ok bCkpt := by
    apply slice_index_usize_nv s 7#usize; rw [hsval, nvCheckpointRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_tail : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
      { start := 176#usize } = .ok (Array.to_slice (Array.repeat 16#usize 0#u8)) := by
    apply slice_range_from_arr s 176#usize (Array.repeat 16#usize 0#u8) (by rw [hslen]; decide)
    rw [hsval, nvCheckpointRaw]
    have hsplit : POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC.val ++
        ([POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION, 8#u8,
          aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, bCkpt] ++
        (master.val ++ (domain.val ++ ((core.num.U64.to_le_bytes 0#u64).val ++
        ((nvDigestBytes globalRoot).val ++ ((Array.repeat 64#usize 0#u8).val ++
        (Array.repeat 16#usize 0#u8).val)))))) =
        (((((((POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC.val ++
          [POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION, 8#u8,
            aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION, bCkpt]) ++
          master.val) ++ domain.val) ++ (core.num.U64.to_le_bytes 0#u64).val) ++
          (nvDigestBytes globalRoot).val) ++ (Array.repeat 64#usize 0#u8).val) ++
          (Array.repeat 16#usize 0#u8).val) := by
      simp [List.append_assoc]
    rw [hsplit, List.drop_append_of_le_length (by simp [arr_val_len])]
    simp [arr_val_len]
  have h_master : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice master) := by
    apply slice_range_arr s 8#usize 40#usize master (by decide) (by rw [hslen]; decide)
    rw [hsval, nvCheckpointRaw, ← List.append_assoc]
    exact list_slice_mid _ master.val _ 8 40 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_domain : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 40#usize, «end» := 72#usize } = .ok (Array.to_slice domain) := by
    apply slice_range_arr s 40#usize 72#usize domain (by decide) (by rw [hslen]; decide)
    rw [hsval, nvCheckpointRaw, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ domain.val _ 40 72 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_seq : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 72#usize, «end» := 80#usize } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes 0#u64)) := by
    apply slice_range_arr s 72#usize 80#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvCheckpointRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (core.num.U64.to_le_bytes 0#u64).val _ 72 80
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_root : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 80#usize, «end» := 112#usize } =
      .ok (Array.to_slice (nvDigestBytes globalRoot)) := by
    apply slice_range_arr s 80#usize 112#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvCheckpointRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc]
    exact list_slice_mid _ (nvDigestBytes globalRoot).val _ 80 112
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_lanes_slice : s.val.slice 112 (112 + 64) = List.replicate 64 0#u8 := by
    have hm64 : s.val.slice 112 176 = (Array.repeat 64#usize 0#u8).val := by
      rw [hsval, nvCheckpointRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
        ← List.append_assoc, ← List.append_assoc]
      exact list_slice_mid _ (Array.repeat 64#usize 0#u8).val _ 112 176
        (by simp [arr_val_len]) (by simp [arr_val_len])
    simpa [Array.repeat_val] using hm64
  have h_lanes : lane_sequences_at s 112#usize = .ok (Array.repeat 8#usize 0#u64) :=
    nv_lane_sequences_at_zero s 112#usize (by rw [hslen]; decide) h_lanes_slice
  unfold decode_pool_v1_pair_forest_checkpoint_v1
  simp only [hlen, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
    POOL_V1_PAIR_FOREST_LANE_COUNT, nv_cast8_u8,
    CHECKPOINT_MASTER_OFFSET, CHECKPOINT_DOMAIN_OFFSET, CHECKPOINT_SEQUENCE_OFFSET,
    CHECKPOINT_GLOBAL_ROOT_OFFSET, CHECKPOINT_LANE_SEQUENCES_OFFSET,
    h_magic, slice_ne_self_arr ContractNe,
    h_i4, h_i5, h_i6, h_i7, h_tail, nv_any_nonzero_byte_zero,
    h_master, h_domain, h_seq, h_root,
    copy_array_self_arr, nv_shared_array_slice, core.result.Result.unwrap,
    nv_decode_digest_canonical globalRoot hroot,
    nv_u64_bytes_roundtrip, h_lanes, nv_any_lane_seq_above_cap_zero,
    byte_array_eq_zero_false_nv master hm,
    byte_array_eq_zero_false_nv domain hd,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, lift, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

theorem nv_decode_checkpoint_box
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (d : HonestSpend.Data) (bCkpt : U8)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8) :
    r1_pool_adapter.decode_checkpoint_box
      (alloc.vec.Vec.deref (nvCheckpointVec (bytes32Of d.pool) (bytes32Of d.domain)
        (digestOf (HonestSpend.statement d).anchor) bCkpt)) =
      .ok (.Ok (nvCheckpointOf d bCkpt)) := by
  have hd := nv_decode_checkpoint_v1_gen ContractNe (bytes32Of d.pool) (bytes32Of d.domain)
    (digestOf (HonestSpend.statement d).anchor) bCkpt hpool hdom (digestOf_mem_canon _)
  unfold r1_pool_adapter.decode_checkpoint_box nvCheckpointOf
  simp only [hd, bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]

#check @nv_decode_checkpoint_v1_gen
#check @nv_decode_checkpoint_box
#print axioms nv_decode_checkpoint_v1_gen
#print axioms nv_decode_checkpoint_box
end AspisBlitzRustNV
end
