import AspisBlitzRustNV3Codec3Withdraw

/-! Codec 5a (JOB nv3a): `validate_verified_afterstate` and
`encode_pool_v1_pair_verified_afterstate_v1` (688 bytes)
on abstract `d : HonestSpend.Data`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1
open AspisRefine AspisRefine.Semantic
open aspis_statement.atomic_statement
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_terminal
attribute [local instance] Classical.propDecidable

/-! ### Basic constants and canonicality helpers -/

theorem nv_pair_capacity_eq :
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY = .ok 1048576#u64 := by
  have hs : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
      ⦃ fun out => out.val = 2 ^ 20 ⦄ := by
    unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
    step*
  obtain ⟨out, he, hv⟩ := spec_res_nv hs
  have hval : out = 1048576#u64 := by
    apply UScalar.val_eq_imp; simpa using hv
  simpa only [hval] using he

theorem nv_afterstate_bytes_eq :
    POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES = .ok 688#usize := by
  unfold POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES POOL_V1_PAIR_VERIFIED_AFTERSTATE_PAYLOAD_BYTES
  exact AspisRefine.Parser.usize_add_result _ _ _ (by decide)

theorem nv_profile_digest_is_canonical (a : Array U32 8#usize)
    (hc : ∀ x ∈ a.val, CanonM31 x) :
    aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical a = .ok true := by
  have hsame : aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical a =
      aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical a := by
    unfold aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical
      aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop
      aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop
    congr 1
  rw [hsame]
  exact nv_digest_is_canonical a hc

def nvFrontierAt (a : Array (Array U32 8#usize) 20#usize) (i : Fin 20) : Array U32 8#usize :=
  a.val[i.val]'(by have := a.property; scalar_tac)

theorem nv_frontier_indices (i : Usize) (h : i.val < 20) :
    (Usize.wrapping_mul 32#usize i).val = 32 * i.val ∧
    (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)).val = 48 + 32 * i.val ∧
    (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val =
      80 + 32 * i.val ∧
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  have hs : 688 < UScalar.size .Usize := by
    simpa only [Usize.size, UScalar.size, UScalar.ofNatCore_val_eq] using (688#usize).hSize
  have hm : (Usize.wrapping_mul 32#usize i).val = 32 * i.val := by
    rw [Usize.wrapping_mul_val_eq]; simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have ha : (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)).val = 48 + 32 * i.val := by
    rw [Usize.wrapping_add_val_eq, hm]; simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hm, ha, ?_, ?_⟩
  · rw [Usize.wrapping_add_val_eq, ha]; simp only [UScalar.ofNatCore_val_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Usize.wrapping_add_val_eq]; simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by omega)

/-! ### `validate_verified_afterstate` -/

private theorem nv_validate_afterstate_loop (f : Array (Array U32 8#usize) 20#usize)
    (hc : ∀ j : Fin 20, ∀ x ∈ (nvFrontierAt f j).val, CanonM31 x)
    (i : Usize) (hi : i.val ≤ 20) :
    validate_verified_afterstate_loop f i = .ok (.Ok ()) := by
  have hl : f.val.length = 20 := by have := f.property; scalar_tac
  have hlen : Slice.len (Array.to_slice f) = 20#usize := by
    apply UScalar.val_eq_imp
    simp [Array.to_slice, Slice.len, hl]
  by_cases hlt : i.val < 20
  · have hlt' : i < 20#usize := by simpa only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq] using hlt
    have hidx : Array.index_usize f i = .ok (nvFrontierAt f ⟨i.val, hlt⟩) := by
      simp [Array.index_usize, nvFrontierAt, hl, hlt]
    unfold validate_verified_afterstate_loop
    rewrite [loop.eq_1]
    simp only [validate_verified_afterstate_loop.body, Aeneas.Std.lift, bind_ok,
      hlen, hlt', ↓reduceIte, hidx, nv_profile_digest_is_canonical _ (hc ⟨i.val, hlt⟩)]
    have _hn := (nv_frontier_indices i hlt).2.2.2
    have hnext := nv_validate_afterstate_loop f hc (Usize.wrapping_add i 1#usize) (by omega)
    unfold validate_verified_afterstate_loop at hnext
    simpa only [validate_verified_afterstate_loop.body, Aeneas.Std.lift, bind_ok, hlen] using hnext
  · have hlt' : ¬ i < 20#usize := by simpa only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq] using hlt
    unfold validate_verified_afterstate_loop
    rewrite [loop.eq_1]
    simp only [validate_verified_afterstate_loop.body, Aeneas.Std.lift, bind_ok,
      hlen, hlt', ↓reduceIte]
termination_by 20 - i.val
decreasing_by
  have hn := (nv_frontier_indices i hlt).2.2.2
  omega

theorem nv_validate_afterstate_general (a : PoolV1PairVerifiedAfterstateV1)
    (hpos : 0 < a.next_pair_index.val) (hbnd : a.next_pair_index.val ≤ 1048576)
    (hroot : ∀ x ∈ a.next_root.val, CanonM31 x)
    (hfront : ∀ j : Fin 20, ∀ x ∈ (nvFrontierAt a.next_frontier j).val, CanonM31 x) :
    validate_verified_afterstate a = .ok (.Ok ()) := by
  have hnz : a.next_pair_index ≠ 0#u64 := by scalar_tac
  have hle : ¬ a.next_pair_index > 1048576#u64 := by scalar_tac
  unfold validate_verified_afterstate
  simp only [hnz, ↓reduceIte, nv_pair_capacity_eq, bind_ok, hle,
    nv_profile_digest_is_canonical _ hroot,
    nv_validate_afterstate_loop a.next_frontier hfront 0#usize (by scalar_tac)]

theorem nv_validate_afterstate (d : HonestSpend.Data) :
    validate_verified_afterstate (nvAfterstate d) = .ok (.Ok ()) := by
  apply nv_validate_afterstate_general
  · simp [nvAfterstate]
  · simp [nvAfterstate]
  · exact digestOf_mem_canon (HonestSpend.statement d).nextRoot
  · intro j
    exact nvNextFrontierRust_canon d ⟨j.val, by have := j.isLt; scalar_tac⟩

/-! ### Symbolic 688-byte wire image for `encode_pool_v1_pair_verified_afterstate_v1` -/

def nvZero688 : Array U8 688#usize := Array.repeat 688#usize 0#u8
attribute [local irreducible] nvZero688

def nvAfterstateHeader (a : PoolV1PairVerifiedAfterstateV1) : Array U8 688#usize :=
  (((((((nvZero688.setSlice! 0 [65#u8, 83#u8, 74#u8, 65#u8]).set 4#usize 1#u8).set
    5#usize 1#u8).set 6#usize 1#u8).set 7#usize 1#u8).setSlice!
    8 (core.num.U64.to_le_bytes a.next_pair_index).val).setSlice!
    16 (nvDigestBytes a.next_root).val)

def nvFrontierIter (a : Array (Array U32 8#usize) 20#usize) (i : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array U32 8#usize)) :=
  ⟨⟨Array.to_slice a, i.val⟩, i⟩

def nvFrontierPut (bytes : Array U8 688#usize) (i : Nat) (dg : Array U32 8#usize) :
    Array U8 688#usize :=
  Array.from (List.setSlice! bytes.val (48 + 32 * i) (nvDigestBytes dg).val) (by simp)

def nvFrontierLoopSpec (f : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Nat) : Array U8 688#usize :=
  if h : i < 20 then
    nvFrontierLoopSpec f (nvFrontierPut bytes i (nvFrontierAt f ⟨i, h⟩)) (i + 1)
  else
    bytes
termination_by 20 - i

def nvAfterstateWire (a : PoolV1PairVerifiedAfterstateV1) : Array U8 688#usize :=
  nvFrontierLoopSpec a.next_frontier (nvAfterstateHeader a) 0

private theorem nv_frontier_encode_step (f : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Usize) (hi : i.val < 20) :
    encode_pool_v1_pair_verified_afterstate_v1_loop.body (nvFrontierIter f i) bytes =
      .ok (.cont (nvFrontierIter f (Usize.wrapping_add i 1#usize),
        nvFrontierPut bytes i.val (nvFrontierAt f ⟨i.val, hi⟩))) := by
  obtain ⟨hm, ha, he, hn⟩ := nv_frontier_indices i hi
  have hl : f.val.length = 20 := by have := f.property; scalar_tac
  have hb : bytes.val.length = 688 := by have := bytes.property; scalar_tac
  have hs : (i + 1#usize : Result Usize) = .ok (Usize.wrapping_add i 1#usize) := by
    change UScalar.add i 1#usize = _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    have hh := (Usize.wrapping_add i 1#usize).hBounds
    rw [hn] at hh
    change i.val + 1 < 2 ^ System.Platform.numBits at hh
    simp [hh, Result.ofOption]
    congr 1
    simpa only [Usize.wrapping_add_val_eq, UScalar.bv_toNat, UScalar.size_def] using hn.symm
  have hsize : 688 < Usize.size := by simpa using (688#usize).hSize
  have hm' : (32 * i.val) % Usize.size = 32 * i.val := Nat.mod_eq_of_lt (by omega)
  have ha' : (48 + 32 * i.val) % Usize.size = 48 + 32 * i.val := Nat.mod_eq_of_lt (by omega)
  have he' : (48 + 32 * i.val + 32) % Usize.size = 80 + 32 * i.val := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hend : 80 + 32 * i.val ≤ 688 := by omega
  have hdiff : 80 + 32 * i.val - (48 + 32 * i.val) = 32 := by omega
  have hrem : 32 ≤ 688 - (48 + 32 * i.val) := by omega
  simp [encode_pool_v1_pair_verified_afterstate_v1_loop.body, nvFrontierIter, nvFrontierAt,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,
    hs, hm, ha, he, hn, hl, hb, hi, hend, hrem, hm', ha', he', hdiff,
    nv_encode_digest_canonical,
    Aeneas.Std.lift, Array.to_slice, Slice.len, Slice.length,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice, Array.from_slice, List.slice, nvFrontierPut,
    Nat.min_eq_left hend, Nat.min_eq_left hrem]

private theorem nv_frontier_encode_loop (f : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Usize) (hi : i.val ≤ 20) :
    encode_pool_v1_pair_verified_afterstate_v1_loop (nvFrontierIter f i) bytes =
      .ok (nvFrontierLoopSpec f bytes i.val) := by
  by_cases hlt : i.val < 20
  · have hn := (nv_frontier_indices i hlt).2.2.2
    unfold encode_pool_v1_pair_verified_afterstate_v1_loop
    rewrite [loop.eq_1]
    dsimp only
    rw [nv_frontier_encode_step f bytes i hlt]
    simp only [bind_ok]
    unfold nvFrontierLoopSpec
    rw [dite_eq_left hlt]
    have hrec := nv_frontier_encode_loop f
      (nvFrontierPut bytes i.val (nvFrontierAt f ⟨i.val, hlt⟩))
      (Usize.wrapping_add i 1#usize) (by omega)
    rw [hn] at hrec
    exact hrec
  · have heq : i.val = 20 := by omega
    have hl : f.val.length = 20 := by have := f.property; scalar_tac
    unfold encode_pool_v1_pair_verified_afterstate_v1_loop
    rewrite [loop.eq_1]
    simp [encode_pool_v1_pair_verified_afterstate_v1_loop.body, nvFrontierIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next,
      Array.to_slice, Slice.len, hl, heq]
    unfold nvFrontierLoopSpec
    rw [dite_eq_right (by decide)]
termination_by 20 - i.val
decreasing_by
  have _hn := (nv_frontier_indices i hlt).2.2.2
  omega

private theorem nv_index_mut_range_to {M E : Usize} (arr : Array U8 M) (hE : E.val ≤ M.val) :
    core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
      arr { «end» := E } =
    .ok (Slice.from (arr.val.take E.val) (by have := arr.property; rw [List.length_take, this]; scalar_tac),
         fun s' => arr.setSlice! 0 s'.val) := by
  have hm : arr.val.length = M.val := arr.property
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    Array.to_slice, Array.from_slice, Slice.length, Slice.from_val, List.slice, List.drop_zero,
    Nat.sub_zero, hm, hE, ↓reduceIte, bind_tc_eq, bind_ok]
  apply congrArg Result.ok
  apply Prod.ext
  · rfl
  · funext s'
    simp only [List.length_setSlice!, hm, ↓reduceDIte]
    apply Aeneas.Std.Array.ext; rfl

private theorem nv_index_mut_range {M : Usize} (arr : Array U8 M) (a b : Usize)
    (hab : a.val ≤ b.val) (hbM : b.val ≤ M.val) :
    core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
      arr { start := a, «end» := b } =
    .ok (Slice.from (arr.val.slice a.val b.val)
           (by have := arr.property; simp [List.slice, this]; scalar_tac),
         fun s' => arr.setSlice! a.val s'.val) := by
  have hm : arr.val.length = M.val := arr.property
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice, Array.from_slice, Slice.length, Slice.from_val,
    hm, UScalar.le_equiv, hab, hbM, and_self, ↓reduceIte, bind_tc_eq, bind_ok]
  apply congrArg Result.ok
  apply Prod.ext
  · rfl
  · funext s'
    simp only [List.length_setSlice!, hm, ↓reduceDIte]
    apply Aeneas.Std.Array.ext; rfl

private theorem nv_copy_from_slice_len (dst src : Slice U8) (h : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = .ok src := by
  have hlen : Slice.len dst = Slice.len src := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using h
  simp [core.slice.Slice.copy_from_slice, hlen]

private theorem nv_array_update_set {M : Usize} (arr : Array U8 M) (i : Usize) (v : U8)
    (hi : i.val < M.val) :
    Array.update arr i v = .ok (arr.set i v) := by
  simp [Array.update, arr.property, hi]; rfl

theorem nv_encode_afterstate_general (a : PoolV1PairVerifiedAfterstateV1)
    (hv : validate_verified_afterstate a = .ok (.Ok ())) :
    encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok (nvAfterstateWire a)) := by
  unfold encode_pool_v1_pair_verified_afterstate_v1
  rw [hv]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    nv_encode_digest_canonical, Aeneas.Std.lift,
    POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC, POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION]
  have hzero : Array.repeat 688#usize 0#u8 = nvZero688 := by unfold nvZero688; rfl
  rw [hzero]
  rw [nv_index_mut_range_to nvZero688 (by decide)]; simp only [bind_ok, Aeneas.Std.uncurry]
  rw [nv_copy_from_slice_len _ _ (by simp only [Slice.from_val, Array.to_slice, List.length_take, arr_val_len]; decide)]; simp only [bind_ok]
  rw [nv_array_update_set _ 4#usize 1#u8 (by decide)]; simp only [bind_ok]
  rw [nv_array_update_set _ 5#usize 1#u8 (by decide)]; simp only [bind_ok]
  rw [nv_array_update_set _ 6#usize 1#u8 (by decide)]; simp only [bind_ok]
  rw [nv_array_update_set _ 7#usize 1#u8 (by decide)]; simp only [bind_ok]
  rw [nv_index_mut_range _ 8#usize 16#usize (by decide) (by decide)]; simp only [bind_ok, Aeneas.Std.uncurry]
  rw [nv_copy_from_slice_len _ _ (by simp only [Slice.from_val, Array.to_slice, List.slice, List.length_take, List.length_drop, arr_val_len]; decide)]; simp only [bind_ok]
  rw [nv_index_mut_range _ 16#usize 48#usize (by decide) (by decide)]; simp only [bind_ok, Aeneas.Std.uncurry]
  rw [nv_copy_from_slice_len _ _ (by simp only [Slice.from_val, Array.to_slice, List.slice, List.length_take, List.length_drop, arr_val_len]; decide)]; simp only [bind_ok]
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have hiter : (⟨⟨Array.to_slice a.next_frontier, 0⟩, 0#usize⟩ :
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array U32 8#usize))) =
      nvFrontierIter a.next_frontier 0#usize := rfl
  rw [hiter]
  simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val, UScalar.ofNatCore_val_eq]
  have hhdr : (((((((nvZero688.setSlice! 0 [65#u8, 83#u8, 74#u8, 65#u8]).set 4#usize 1#u8).set
      5#usize 1#u8).set 6#usize 1#u8).set 7#usize 1#u8).setSlice!
      8 (core.num.U64.to_le_bytes a.next_pair_index).val).setSlice!
      16 (nvDigestBytes a.next_root).val) = nvAfterstateHeader a := rfl
  rw [hhdr, nv_frontier_encode_loop a.next_frontier (nvAfterstateHeader a) 0#usize (by scalar_tac),
    bind_ok]
  rfl

theorem nv_encode_afterstate (d : HonestSpend.Data) :
    encode_pool_v1_pair_verified_afterstate_v1 (nvAfterstate d) =
      .ok (.Ok (nvAfterstateWire (nvAfterstate d))) :=
  nv_encode_afterstate_general (nvAfterstate d) (nv_validate_afterstate d)

#check @nv_validate_afterstate
#check @nv_encode_afterstate
#print axioms nv_validate_afterstate
#print axioms nv_encode_afterstate
end AspisBlitzRustNV
end
