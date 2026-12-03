import AspisBlitzRustNV3B2Master

/-! Part 3 (JOB nv3b): `r1_pool_adapter.decode_lane_from_pool_release` (768 bytes)
on abstract `d : HonestSpend.Data`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1
open AspisRefine AspisRefine.Semantic
open aspis_statement.pool_v1.format
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.incremental_merkle
attribute [local instance] Classical.propDecidable

/-! ### Flatten-slice helper & M31 digest equality -/

private theorem list_flatten_length_uniform {α : Type} (L : List (List α)) (w : Nat)
    (hw : ∀ x ∈ L, x.length = w) :
    L.flatten.length = L.length * w := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have hhd : hd.length = w := hw hd (by simp)
    have htl : ∀ x ∈ tl, x.length = w := fun x hx => hw x (by simp [hx])
    simp only [List.flatten_cons, List.length_append, List.length_cons, hhd, ih htl, Nat.add_mul,
      Nat.one_mul]
    omega

private theorem list_flatten_slice_uniform {α : Type} (L : List (List α)) (w k : Nat)
    (hw : ∀ x ∈ L, x.length = w) (hk : k < L.length) :
    L.flatten.slice (w * k) (w * k + w) = L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    have hhd : hd.length = w := hw hd (by simp)
    have htl : ∀ x ∈ tl, x.length = w := fun x hx => hw x (by simp [hx])
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.slice, List.drop_zero,
        Nat.sub_zero, List.getElem_cons_zero]
      exact list_take_append_left hd tl.flatten w hhd
    | succ k' =>
      have hk' : k' < tl.length := by simpa using hk
      have hmul : w * (k' + 1) = hd.length + w * k' := by rw [hhd, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have hsub : w * (k' + 1) + w - w * (k' + 1) = w := by omega
      have hdrop : (hd ++ tl.flatten).drop (w * (k' + 1)) = tl.flatten.drop (w * k') := by
        rw [hmul, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          Nat.add_sub_cancel_left]
      simp only [List.flatten_cons, List.slice, hsub, hdrop, List.getElem_cons_succ]
      have hih := ih k' htl hk'
      simpa only [List.slice, show w * k' + w - w * k' = w by omega] using hih

theorem m31_inst_slice_eq_self_nv (a : Slice aspis_core.field.M31) :
    core.slice.cmp.PartialEqSlice.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a = .ok true := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a (by
      intro x y
      simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
        core.cmp.PartialEq.ne.default, bind_tc_eq])
  obtain ⟨out, he, hp⟩ := spec_res_nv hs
  rw [he]
  cases out <;> simp_all

theorem m31_inst_array_eq_self_nv {n : Usize} (a : Array aspis_core.field.M31 n) :
    core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a = .ok true := by
  have hs := m31_inst_slice_eq_self_nv (Array.to_slice a)
  simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice, Slice.eq_iff, Slice.length, Array.length, Slice.from, Slice.val,
    Data.ListN.ListN.from_to_inverse] using hs

theorem m31_inst_array_ne_self_nv {n : Usize} (a : Array aspis_core.field.M31 n) :
    core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a = .ok false := by
  simp [core.array.equality.PartialEqArray.ne, core.cmp.PartialEq.ne.default,
    m31_inst_array_eq_self_nv, bind_tc_eq]

theorem nv_v7_empty_roots_eq :
    r1_pool_adapter.v7_pair_empty_roots.V7_PAIR_EMPTY_ROOTS =
      constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 := by
  unfold r1_pool_adapter.v7_pair_empty_roots.V7_PAIR_EMPTY_ROOTS
    constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
  apply Aeneas.Std.Array.ext
  rfl

theorem emptyRoot20Rust_canon : ∀ x ∈ emptyRoot20Rust.val, CanonM31 x := by
  intro x hx
  unfold emptyRoot20Rust at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj8 : j < 8 := by
    have hp := (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨20, by scalar_tac⟩).property
    have h8 : (8#usize).val = 8 := by scalar_tac
    omega
  exact (semB_empty_table ⟨20, by omega⟩ ⟨j, hj8⟩).1

/-! ### 768-byte lane image and tree suffix -/

def nvEmptyFrontierLists : List (List U8) :=
  List.ofFn (fun level : Fin 20 =>
    (nvDigestBytes (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
      ⟨level.val, by scalar_tac⟩)).val)

def nvEmptyFrontierBytes : List U8 :=
  nvEmptyFrontierLists.flatten

theorem nvEmptyFrontierBytes_len : nvEmptyFrontierBytes.length = 640 := by
  unfold nvEmptyFrontierBytes
  rw [list_flatten_length_uniform nvEmptyFrontierLists 32]
  · simp [nvEmptyFrontierLists]
  · intro x hx
    simp only [nvEmptyFrontierLists, List.mem_ofFn] at hx
    obtain ⟨level, rfl⟩ := hx
    exact arr_val_len _

theorem nvEmptyFrontierBytes_slice (k : Nat) (hk : k < 20) :
    nvEmptyFrontierBytes.slice (32 * k) (32 * k + 32) =
      (nvDigestBytes (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
        ⟨k, by scalar_tac⟩)).val := by
  unfold nvEmptyFrontierBytes
  have hlen : k < nvEmptyFrontierLists.length := by simp [nvEmptyFrontierLists, hk]
  rw [list_flatten_slice_uniform nvEmptyFrontierLists 32 k _ hlen]
  · simp only [nvEmptyFrontierLists, List.getElem_ofFn]
  · intro x hx
    simp only [nvEmptyFrontierLists, List.mem_ofFn] at hx
    obtain ⟨level, rfl⟩ := hx
    exact arr_val_len _

def nvLaneTreeRaw : List U8 :=
  POOL_V1_TREE_STATE_MAGIC.val ++
  ([POOL_V1_TREE_STATE_VERSION, 20#u8, POOL_V1_TREE_HASH_VERSION,
    POOL_V1_DIGEST_ENCODING_VERSION] ++
  ((core.num.U64.to_le_bytes 0#u64).val ++
  ((nvDigestBytes emptyRoot20Rust).val ++
  nvEmptyFrontierBytes)))

theorem nvLaneTreeRaw_len : nvLaneTreeRaw.length = 688 := by
  simp only [nvLaneTreeRaw, List.length_append, List.length_cons, List.length_nil,
    arr_val_len, nvEmptyFrontierBytes_len]
  rfl

def nvLaneTreeArr : Array U8 688#usize :=
  Array.from nvLaneTreeRaw (by rw [nvLaneTreeRaw_len]; rfl)

def nvLaneRaw (master : Array U8 32#usize) (laneId bLane : U8) : List U8 :=
  POOL_V1_PAIR_FOREST_LANE_MAGIC.val ++
  ([POOL_V1_PAIR_FOREST_LANE_VERSION, laneId, 8#u8, 20#u8] ++
  (nvMasterFormatBinding.val ++
  (master.val ++
  ([bLane] ++
  ((Array.repeat 7#usize 0#u8).val ++
  nvLaneTreeArr.val)))))

theorem nvLaneRaw_len (master : Array U8 32#usize) (laneId bLane : U8) :
    (nvLaneRaw master laneId bLane).length = 768 := by
  simp only [nvLaneRaw, List.length_append, List.length_cons, List.length_nil, arr_val_len]
  rfl

def nvLaneVec (master : Array U8 32#usize) (laneId bLane : U8) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (nvLaneRaw master laneId bLane) (by
    rw [nvLaneRaw_len]; scalar_tac)

def nvLaneOf (d : HonestSpend.Data) (bLane : U8) : PoolV1PairForestLaneStateV1 where
  bump := bLane
  master := bytes32Of d.pool
  lane_id := nvOutputLane d
  tree := {
    next_leaf_index := 0#u64
    root := emptyRoot20Rust
    frontier := emptyRootsRust }

/-! ### `r1_pool_adapter.lane_frontier` on `nvLaneTreeArr` at `next_leaf_index = 0` -/

private theorem nv_tree_frontier_range (i : Usize) (hi : i.val < 20) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice nvLaneTreeArr)
      { start := Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i),
        «end» := Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i))
          32#usize } =
      .ok (Array.to_slice (nvDigestBytes
        (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨i.val, by scalar_tac⟩))) := by
  have hsz : 688 < Usize.size := by simpa using (688#usize).hSize
  have hmul : (Usize.wrapping_mul 32#usize i).val = 32 * i.val := by
    rw [Usize.wrapping_mul_val_eq]
    simpa using Nat.mod_eq_of_lt (by omega : 32 * i.val < Usize.size)
  have hstart : (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)).val =
      48 + 32 * i.val := by
    rw [Usize.wrapping_add_val_eq, hmul]
    simpa using Nat.mod_eq_of_lt (by omega : 48 + 32 * i.val < Usize.size)
  have hstop : (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i))
      32#usize).val = 48 + 32 * i.val + 32 := by
    rw [Usize.wrapping_add_val_eq, hstart]
    simpa using Nat.mod_eq_of_lt (by omega : 48 + 32 * i.val + 32 < Usize.size)
  have hslen : (Array.to_slice nvLaneTreeArr).val.length = 688 := by
    simp [Array.to_slice, nvLaneTreeArr, nvLaneTreeRaw_len]
  apply slice_range_arr (Array.to_slice nvLaneTreeArr) _ _ _ (by omega) (by rw [hslen]; omega)
  rw [hstart, hstop]
  set pre := (((POOL_V1_TREE_STATE_MAGIC.val ++
      [POOL_V1_TREE_STATE_VERSION, 20#u8, POOL_V1_TREE_HASH_VERSION,
        POOL_V1_DIGEST_ENCODING_VERSION]) ++
      (core.num.U64.to_le_bytes 0#u64).val) ++
      (nvDigestBytes emptyRoot20Rust).val)
  have hsval : (Array.to_slice nvLaneTreeArr).val = pre ++ nvEmptyFrontierBytes := by
    simp only [pre, Array.to_slice, Slice.from_val, nvLaneTreeArr, Array.from_val, nvLaneTreeRaw,
      List.append_assoc]
  have hpre : pre.length = 48 := by simp [pre, arr_val_len]
  rw [hsval, List.slice, show 48 + 32 * i.val + 32 - (48 + 32 * i.val) = 32 by omega,
    show 48 + 32 * i.val = pre.length + 32 * i.val by omega,
    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
  simpa only [List.slice, show 32 * i.val + 32 - 32 * i.val = 32 by omega] using
    nvEmptyFrontierBytes_slice i.val hi

private theorem nv_lane_frontier_loop_ok
    (state : Array (Array aspis_core.field.M31 8#usize) 20#usize) (i : Usize) (hi : i.val ≤ 20)
    (hprev : ∀ j : Fin 20, j.val < i.val →
      state.val[j.val]'(by have := state.property; scalar_tac) =
      emptyRootsRust.val[j.val]'(by have := emptyRootsRust.property; scalar_tac)) :
    r1_pool_adapter.lane_frontier_loop (Array.to_slice nvLaneTreeArr) 0#u64 state true i =
      .ok (emptyRootsRust, true) := by
  by_cases hlt : i.val < 20
  · have hstep : i < 20#usize := (UScalar.lt_equiv _ _).mpr hlt
    have hnext : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have h20 : 20 < Usize.size := by simpa using (20#usize).hSize
      rw [Usize.wrapping_add_val_eq]
      simpa using Nat.mod_eq_of_lt (by omega : i.val + 1 < Usize.size)
    have hcanon : ∀ x ∈ (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
        ⟨i.val, by scalar_tac⟩).val, CanonM31 x := by
      rw [← emptyRootsRust_at ⟨i.val, hlt⟩]
      exact emptyRootsRust_canon ⟨i.val, by scalar_tac⟩
    have hidx_empty : Array.index_usize constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 i =
        .ok (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨i.val, by scalar_tac⟩) :=
      array_index_at constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 i (by scalar_tac)
    have hupd : Array.update state i
        (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨i.val, by scalar_tac⟩) =
        .ok (Aeneas.Std.Array.set state i
          (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨i.val, by scalar_tac⟩)) := by
      simp [Array.update, hlt]; rfl
    have hbody : r1_pool_adapter.lane_frontier_loop.body (Array.to_slice nvLaneTreeArr) 0#u64
        state true i =
        .ok (.cont (Aeneas.Std.Array.set state i
          (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨i.val, by scalar_tac⟩),
          true, Usize.wrapping_add i 1#usize)) := by
      unfold r1_pool_adapter.lane_frontier_loop.body r1_pool_adapter.lane_frontier_node
        POOL_V1_PAIR_TREE_DEPTH
      simp only [hstep, ↓reduceIte, lift, bind_ok, nv_tree_frontier_range i hlt,
        nv_shared_array_slice, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        nv_decode_digest_canonical _ hcanon, nv_v7_empty_roots_eq, hidx_empty,
        m31_inst_array_ne_self_nv, Bool.false_eq_true, ite_self, hupd]
      rfl
    unfold r1_pool_adapter.lane_frontier_loop
    rw [loop.eq_1]
    dsimp only
    rw [hbody, bind_ok]
    apply nv_lane_frontier_loop_ok _ (Usize.wrapping_add i 1#usize) (by omega)
    intro j hj
    by_cases heq : j.val = i.val
    · have hj_lt : j.val < state.val.length := by have := state.property; scalar_tac
      simp only [Aeneas.Std.Array.set_val_eq, heq, List.getElem_set_self]
      simpa [Semantic.arrayAt] using (emptyRootsRust_at ⟨i.val, hlt⟩).symm
    · simp only [Aeneas.Std.Array.set_val_eq, List.getElem_set_ne (Ne.symm heq)]
      exact hprev j (by omega)
  · have hnot : ¬ (i < 20#usize) := by
      rw [UScalar.lt_equiv]; simpa using (show ¬ i.val < 20 by omega)
    have hst : state = emptyRootsRust := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem
      · have h1 := state.property; have h2 := emptyRootsRust.property; scalar_tac
      · intro j hj1 hj2
        exact hprev ⟨j, by have := state.property; scalar_tac⟩ (by omega)
    subst hst
    have hbody : r1_pool_adapter.lane_frontier_loop.body (Array.to_slice nvLaneTreeArr) 0#u64
        emptyRootsRust true i = .ok (.done (emptyRootsRust, true)) := by
      unfold r1_pool_adapter.lane_frontier_loop.body POOL_V1_PAIR_TREE_DEPTH
      simp only [hnot, ↓reduceIte]
    unfold r1_pool_adapter.lane_frontier_loop
    rw [loop.eq_1]
    dsimp only
    rw [hbody, bind_ok]
termination_by 20 - i.val
decreasing_by
  have : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
    have h20 : 20 < Usize.size := by simpa using (20#usize).hSize
    rw [Usize.wrapping_add_val_eq]
    simpa using Nat.mod_eq_of_lt (by omega : i.val + 1 < Usize.size)
  omega

theorem nv_lane_frontier_ok :
    r1_pool_adapter.lane_frontier (Array.to_slice nvLaneTreeArr) 0#u64 =
      .ok (.Ok emptyRootsRust) := by
  have h := nv_lane_frontier_loop_ok
    (Array.repeat 20#usize (Array.repeat 8#usize aspis_core.field.M31.ZERO))
    0#usize (Nat.zero_le _) (fun j hj => by simp at hj)
  unfold r1_pool_adapter.lane_frontier
  simp only [h, bind_ok]
  rfl

theorem nv_lane_account_bytes : POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok 768#usize := by
  unfold POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES POOL_V1_TREE_STATE_ACCOUNT_BYTES
    POOL_V1_TREE_STATE_HEADER_BYTES POOL_V1_TREE_DEPTH POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES
  have h1 : (32#usize * 20#usize : Result Usize) = .ok 640#usize :=
    AspisRefine.Parser.usize_mul_result 32#usize 20#usize 640#usize (by decide)
  have h2 : (48#usize + 640#usize : Result Usize) = .ok 688#usize :=
    AspisRefine.Parser.usize_add_result 48#usize 640#usize 688#usize (by decide)
  have h3 : (80#usize + 688#usize : Result Usize) = .ok 768#usize :=
    AspisRefine.Parser.usize_add_result 80#usize 688#usize 768#usize (by decide)
  rw [h1, bind_ok, h2, bind_ok, h3]

/-! ### Main theorem: `r1_pool_adapter.decode_lane_from_pool_release` (768 bytes) -/

theorem nv_decode_lane_from_pool_release_gen
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (master : Array U8 32#usize) (laneId bLane : U8)
    (hmaster : master.val ≠ List.replicate 32 0#u8)
    (hlane : laneId.val < 8) :
    r1_pool_adapter.decode_lane_from_pool_release
      (alloc.vec.Vec.deref (nvLaneVec master laneId bLane)) =
      .ok (.Ok {
        bump := bLane
        master := master
        lane_id := laneId
        tree := {
          next_leaf_index := 0#u64
          root := emptyRoot20Rust
          frontier := emptyRootsRust } }) := by
  set s := alloc.vec.Vec.deref (nvLaneVec master laneId bLane)
  have hsval : s.val = nvLaneRaw master laneId bLane := by
    rw [vec_deref_val_nv, nvLaneVec, alloc.vec.Vec.from_val]
  have hslen : s.val.length = 768 := by rw [hsval, nvLaneRaw_len]
  have hlen : Slice.len s = 768#usize := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using hslen
  have h_magic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_PAIR_FOREST_LANE_MAGIC) := by
    apply slice_range_to_arr s 4#usize POOL_V1_PAIR_FOREST_LANE_MAGIC (by rw [hslen]; decide)
    rw [hsval, nvLaneRaw]
    exact list_take_append_left _ _ _ (arr_val_len _)
  have h_i4 : Slice.index_usize s 4#usize = .ok POOL_V1_PAIR_FOREST_LANE_VERSION := by
    apply slice_index_usize_nv s 4#usize; rw [hsval, nvLaneRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len])]; simp [arr_val_len]
  have h_i5 : Slice.index_usize s 5#usize = .ok laneId := by
    apply slice_index_usize_nv s 5#usize; rw [hsval, nvLaneRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i6 : Slice.index_usize s 6#usize = .ok 8#u8 := by
    apply slice_index_usize_nv s 6#usize; rw [hsval, nvLaneRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_i7 : Slice.index_usize s 7#usize = .ok 20#u8 := by
    apply slice_index_usize_nv s 7#usize; rw [hsval, nvLaneRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have h_fmt : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 8#usize, «end» := 40#usize } = .ok (Array.to_slice nvMasterFormatBinding) := by
    apply slice_range_arr s 8#usize 40#usize nvMasterFormatBinding (by decide) (by rw [hslen]; decide)
    rw [hsval, nvLaneRaw, ← List.append_assoc]
    exact list_slice_mid _ nvMasterFormatBinding.val _ 8 40 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_master : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 40#usize, «end» := 72#usize } = .ok (Array.to_slice master) := by
    apply slice_range_arr s 40#usize 72#usize master (by decide) (by rw [hslen]; decide)
    rw [hsval, nvLaneRaw, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ master.val _ 40 72 (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_i72 : Slice.index_usize s 72#usize = .ok bLane := by
    apply slice_index_usize_nv s 72#usize
    rw [hsval, nvLaneRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    rw [List.getElem?_append_right (by simp [arr_val_len])]
    simp [arr_val_len]
  have h_res : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := 73#usize, «end» := 80#usize } = .ok (Array.to_slice (Array.repeat 7#usize 0#u8)) := by
    apply slice_range_arr s 73#usize 80#usize _ (by decide) (by rw [hslen]; decide)
    rw [hsval, nvLaneRaw, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc]
    exact list_slice_mid _ (Array.repeat 7#usize 0#u8).val _ 73 80
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have h_tree : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
      { start := 80#usize } = .ok (Array.to_slice nvLaneTreeArr) := by
    apply slice_range_from_arr s 80#usize nvLaneTreeArr (by rw [hslen]; decide)
    rw [hsval, nvLaneRaw]
    have hsplit : POOL_V1_PAIR_FOREST_LANE_MAGIC.val ++
        ([POOL_V1_PAIR_FOREST_LANE_VERSION, laneId, 8#u8, 20#u8] ++
        (nvMasterFormatBinding.val ++ (master.val ++ ([bLane] ++
        ((Array.repeat 7#usize 0#u8).val ++ nvLaneTreeArr.val))))) =
        (((((POOL_V1_PAIR_FOREST_LANE_MAGIC.val ++
          [POOL_V1_PAIR_FOREST_LANE_VERSION, laneId, 8#u8, 20#u8]) ++
          nvMasterFormatBinding.val) ++ master.val) ++ [bLane]) ++
          (Array.repeat 7#usize 0#u8).val) ++ nvLaneTreeArr.val := by
      simp [List.append_assoc]
    rw [hsplit, List.drop_append_of_le_length (by simp [arr_val_len])]
    simp [arr_val_len]
  set t := Array.to_slice nvLaneTreeArr
  have htval : t.val = nvLaneTreeRaw := by
    simp only [t, Array.to_slice, Slice.from_val, nvLaneTreeArr, Array.from_val]
  have htlen : t.val.length = 688 := by rw [htval, nvLaneTreeRaw_len]
  have ht_magic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) t
      { «end» := 4#usize } = .ok (Array.to_slice POOL_V1_TREE_STATE_MAGIC) := by
    apply slice_range_to_arr t 4#usize POOL_V1_TREE_STATE_MAGIC (by rw [htlen]; decide)
    rw [htval, nvLaneTreeRaw]
    exact list_take_append_left _ _ _ (arr_val_len _)
  have ht_i4 : Slice.index_usize t 4#usize = .ok POOL_V1_TREE_STATE_VERSION := by
    apply slice_index_usize_nv t 4#usize; rw [htval, nvLaneTreeRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len])]; simp [arr_val_len]
  have ht_i5 : Slice.index_usize t 5#usize = .ok 20#u8 := by
    apply slice_index_usize_nv t 5#usize; rw [htval, nvLaneTreeRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have ht_i6 : Slice.index_usize t 6#usize = .ok POOL_V1_TREE_HASH_VERSION := by
    apply slice_index_usize_nv t 6#usize; rw [htval, nvLaneTreeRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have ht_i7 : Slice.index_usize t 7#usize = .ok POOL_V1_DIGEST_ENCODING_VERSION := by
    apply slice_index_usize_nv t 7#usize; rw [htval, nvLaneTreeRaw]
    rw [List.getElem?_append_right (by rw [arr_val_len]; decide)]; simp [arr_val_len]
  have ht_nli : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) t
      { start := 8#usize, «end» := 16#usize } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes 0#u64)) := by
    apply slice_range_arr t 8#usize 16#usize _ (by decide) (by rw [htlen]; decide)
    rw [htval, nvLaneTreeRaw, ← List.append_assoc]
    exact list_slice_mid _ (core.num.U64.to_le_bytes 0#u64).val _ 8 16
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have ht_root : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) t
      { start := 16#usize, «end» := 48#usize } =
      .ok (Array.to_slice (nvDigestBytes emptyRoot20Rust)) := by
    apply slice_range_arr t 16#usize 48#usize _ (by decide) (by rw [htlen]; decide)
    rw [htval, nvLaneTreeRaw, ← List.append_assoc, ← List.append_assoc]
    exact list_slice_mid _ (nvDigestBytes emptyRoot20Rust).val _ 16 48
      (by simp [arr_val_len]) (by simp [arr_val_len])
  have hlane_ge : ¬ (core.convert.num.FromUsizeU8.from laneId ≥ 8#usize) := by
    simp only [ge_iff_le, UScalar.le_equiv, core.convert.num.FromUsizeU8.from_val_eq]
    have : (8#usize).val = 8 := by scalar_tac
    omega
  have hcap0 : ¬ (0#u64 > 1048576#u64) := by decide
  have hidx20 : Array.index_usize constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 20#usize =
      .ok emptyRoot20Rust := by
    unfold emptyRoot20Rust
    exact array_index_at constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 20#usize (by scalar_tac)
  have ht_front : r1_pool_adapter.lane_frontier t 0#u64 = .ok (.Ok emptyRootsRust) :=
    nv_lane_frontier_ok
  unfold r1_pool_adapter.decode_lane_from_pool_release
  simp only [nv_lane_account_bytes, hlen,
    POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES, POOL_V1_PAIR_FOREST_LANE_COUNT,
    POOL_V1_PAIR_TREE_DEPTH, nv_cast8_u8, nv_cast20_u8,
    nv_master_format_binding_val, nv_pair_capacity_val,
    h_magic, slice_ne_self_arr ContractNe, h_i4, h_i5, h_i6, h_i7, h_fmt,
    h_master, h_i72, h_res, nv_any_nonzero_byte_zero, h_tree,
    ht_magic, ht_i4, ht_i5, ht_i6, ht_i7, ht_nli, ht_root,
    hlane_ge, hcap0, nv_v7_empty_roots_eq, hidx20,
    copy_array_self_arr, nv_shared_array_slice,
    nv_u64_bytes_roundtrip, nv_decode_digest_canonical emptyRoot20Rust emptyRoot20Rust_canon,
    ht_front,
    byte_array_eq_zero_false_nv master hmaster,
    m31_inst_array_ne_self_nv,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, lift, bne_self_eq_false, ite_self, Bool.false_eq_true, ↓reduceIte]

theorem nv_output_lane_lt (d : HonestSpend.Data) : (nvOutputLane d).val < 8 := by
  unfold nvOutputLane
  simp only [U8.ofNatCore, UScalar.ofNatCore_val_eq]
  exact Nat.mod_lt _ (by decide)

theorem nv_decode_lane_from_pool_release
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (d : HonestSpend.Data) (bLane : U8)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8) :
    r1_pool_adapter.decode_lane_from_pool_release
      (alloc.vec.Vec.deref (nvLaneVec (bytes32Of d.pool) (nvOutputLane d) bLane)) =
      .ok (.Ok (nvLaneOf d bLane)) :=
  nv_decode_lane_from_pool_release_gen ContractNe (bytes32Of d.pool) (nvOutputLane d) bLane
    hpool (nv_output_lane_lt d)

#check @nv_decode_lane_from_pool_release_gen
#check @nv_decode_lane_from_pool_release
#print axioms nv_decode_lane_from_pool_release_gen
#print axioms nv_decode_lane_from_pool_release
end AspisBlitzRustNV
end
