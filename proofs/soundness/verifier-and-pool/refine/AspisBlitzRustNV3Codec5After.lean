import AspisBlitzRustNV3Codec5AfterEnc

/-! Codec 5b (JOB nv3a): `decode_pool_v1_pair_verified_afterstate_v1` (688 bytes,
decode of encode) on abstract `d : HonestSpend.Data`.
Re-exports `nv_validate_afterstate` and `nv_encode_afterstate` from
`AspisBlitzRustNV3Codec5AfterEnc`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std AspisX1
open AspisRefine AspisRefine.Semantic
open aspis_statement.atomic_statement
open aspis_statement.pool_v1.pair_terminal
attribute [local instance] Classical.propDecidable

attribute [local irreducible] nvZero688

/-! ### Header & frontier readback lemmas -/

private theorem nv_arr688_len (x : Array U8 688#usize) : x.length = 688 := by
  have := x.property; scalar_tac

private theorem nv_header_get_lt4 (a : PoolV1PairVerifiedAfterstateV1) (k : Nat) (hk : k < 4) :
    (nvAfterstateHeader a)[k]! = ([65#u8, 83#u8, 74#u8, 65#u8])[k]! := by
  unfold nvAfterstateHeader
  rw [Array.setSlice!_getElem!_prefix _ _ _ _ (by omega),
    Array.setSlice!_getElem!_prefix _ _ _ _ (by omega),
    Array.getElem!_Nat_set_ne _ _ _ _ (by simp only [UScalar.ofNatCore_val_eq]; omega),
    Array.getElem!_Nat_set_ne _ _ _ _ (by simp only [UScalar.ofNatCore_val_eq]; omega),
    Array.getElem!_Nat_set_ne _ _ _ _ (by simp only [UScalar.ofNatCore_val_eq]; omega),
    Array.getElem!_Nat_set_ne _ _ _ _ (by simp only [UScalar.ofNatCore_val_eq]; omega)]
  have h := Array.setSlice!_getElem!_middle nvZero688
    [65#u8, 83#u8, 74#u8, 65#u8] 0 k (by rw [nv_arr688_len]; simp only [List.length_cons, List.length_nil]; omega)
  simpa only [Nat.sub_zero] using h

private theorem nv_header_get_4_7 (a : PoolV1PairVerifiedAfterstateV1) (k : Nat)
    (hk1 : 4 ≤ k) (hk2 : k < 8) :
    (nvAfterstateHeader a)[k]! = 1#u8 := by
  unfold nvAfterstateHeader
  rw [Array.setSlice!_getElem!_prefix _ _ _ _ (by omega),
    Array.setSlice!_getElem!_prefix _ _ _ _ (by omega)]
  interval_cases k
  · rw [Array.getElem!_Nat_set_ne _ _ _ _ (by decide),
      Array.getElem!_Nat_set_ne _ _ _ _ (by decide),
      Array.getElem!_Nat_set_ne _ _ _ _ (by decide)]
    exact Array.getElem!_Nat_set_eq _ 4#usize 4 1#u8 ⟨rfl, by rw [nv_arr688_len]; decide⟩
  · rw [Array.getElem!_Nat_set_ne _ _ _ _ (by decide),
      Array.getElem!_Nat_set_ne _ _ _ _ (by decide)]
    exact Array.getElem!_Nat_set_eq _ 5#usize 5 1#u8 ⟨rfl, by rw [nv_arr688_len]; decide⟩
  · rw [Array.getElem!_Nat_set_ne _ _ _ _ (by decide)]
    exact Array.getElem!_Nat_set_eq _ 6#usize 6 1#u8 ⟨rfl, by rw [nv_arr688_len]; decide⟩
  · exact Array.getElem!_Nat_set_eq _ 7#usize 7 1#u8 ⟨rfl, by rw [nv_arr688_len]; decide⟩

private theorem nv_header_get_8_16 (a : PoolV1PairVerifiedAfterstateV1) (k : Nat)
    (hk1 : 8 ≤ k) (hk2 : k < 16) :
    (nvAfterstateHeader a)[k]! = (core.num.U64.to_le_bytes a.next_pair_index).val[k - 8]! := by
  have hi : (core.num.U64.to_le_bytes a.next_pair_index).val.length = 8 := by
    have := (core.num.U64.to_le_bytes a.next_pair_index).property; scalar_tac
  unfold nvAfterstateHeader
  rw [Array.setSlice!_getElem!_prefix _ _ _ _ (by omega)]
  exact Array.setSlice!_getElem!_middle _ _ _ _ (by rw [nv_arr688_len, hi]; omega)

private theorem nv_header_get_16_48 (a : PoolV1PairVerifiedAfterstateV1) (k : Nat)
    (hk1 : 16 ≤ k) (hk2 : k < 48) :
    (nvAfterstateHeader a)[k]! = (nvDigestBytes a.next_root).val[k - 16]! := by
  have hr : (nvDigestBytes a.next_root).val.length = 32 := by
    have := (nvDigestBytes a.next_root).property; scalar_tac
  unfold nvAfterstateHeader
  exact Array.setSlice!_getElem!_middle _ _ _ _ (by rw [nv_arr688_len, hr]; omega)

private theorem nv_frontier_put_before (bytes : Array U8 688#usize) (dg : Array U32 8#usize)
    (i k : Nat) (hk : k < 48 + 32 * i) :
    (nvFrontierPut bytes i dg)[k]! = bytes[k]! := by
  change (bytes.setSlice! (48 + 32 * i) (nvDigestBytes dg).val)[k]! = _
  exact Array.setSlice!_getElem!_prefix _ _ _ _ hk

private theorem nv_frontier_put_node (bytes : Array U8 688#usize) (dg : Array U32 8#usize)
    (i m : Nat) (hi : i < 20) (hm : m < 32) :
    (nvFrontierPut bytes i dg)[48 + 32 * i + m]! = (nvDigestBytes dg).val[m]! := by
  have hb : bytes.length = 688 := by have := bytes.property; scalar_tac
  have hd : (nvDigestBytes dg).val.length = 32 := by have := (nvDigestBytes dg).property; scalar_tac
  change (bytes.setSlice! (48 + 32 * i) (nvDigestBytes dg).val)[48 + 32 * i + m]! = _
  have h := Array.setSlice!_getElem!_middle bytes (nvDigestBytes dg).val
    (48 + 32 * i) (48 + 32 * i + m) (by rw [hb, hd]; omega)
  simpa only [Nat.add_sub_cancel_left] using h

private theorem nv_frontier_loop_before (f : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i k : Nat) (hk : k < 48 + 32 * i) :
    (nvFrontierLoopSpec f bytes i)[k]! = bytes[k]! := by
  by_cases hlt : i < 20
  · unfold nvFrontierLoopSpec; rw [dite_eq_left hlt]
    rw [nv_frontier_loop_before f _ (i + 1) k (by omega)]
    exact nv_frontier_put_before bytes _ i k hk
  · unfold nvFrontierLoopSpec; rw [dite_eq_right hlt]
termination_by 20 - i

private theorem nv_frontier_loop_block_elem (f : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Nat) (j : Fin 20) (hij : i ≤ j.val)
    (m : Nat) (hm : m < 32) :
    (nvFrontierLoopSpec f bytes i)[48 + 32 * j.val + m]! =
      (nvDigestBytes (nvFrontierAt f j)).val[m]! := by
  have hlt : i < 20 := Nat.lt_of_le_of_lt hij j.isLt
  unfold nvFrontierLoopSpec; rw [dite_eq_left hlt]
  by_cases heq : i = j.val
  · have hj : (⟨i, hlt⟩ : Fin 20) = j := Fin.ext heq
    rw [hj]
    rw [nv_frontier_loop_before f _ (i + 1) (48 + 32 * j.val + m) (by omega)]
    rw [heq]
    exact nv_frontier_put_node bytes _ j.val m j.isLt hm
  · exact nv_frontier_loop_block_elem f _ (i + 1) j (by omega) m hm
termination_by 20 - i

private theorem nv_frontier_loop_block (f : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (j : Fin 20) :
    (nvFrontierLoopSpec f bytes 0).val.slice (48 + 32 * j.val) (80 + 32 * j.val) =
      (nvDigestBytes (nvFrontierAt f j)).val := by
  have hw : (nvFrontierLoopSpec f bytes 0).val.length = 688 := by
    have := (nvFrontierLoopSpec f bytes 0).property; scalar_tac
  have hd : (nvDigestBytes (nvFrontierAt f j)).val.length = 32 := by
    have := (nvDigestBytes (nvFrontierAt f j)).property; scalar_tac
  apply List.ext_getElem
  · rw [List.slice, List.length_take, List.length_drop, hw, hd]; omega
  · intro m hm1 hm2
    have hm : m < 32 := by rw [hd] at hm2; exact hm2
    simp only [List.slice, List.getElem_take, List.getElem_drop]
    have h1 := nv_frontier_loop_block_elem f bytes 0 j (Nat.zero_le _) m hm
    rw [Array.getElem!_Nat_eq, getElem!_pos _ _ (by rw [hw]; omega),
      getElem!_pos _ _ (by rw [hd]; omega)] at h1
    exact h1

private theorem nv_wire_get_lt48 (a : PoolV1PairVerifiedAfterstateV1) (k : Nat) (hk : k < 48) :
    (nvAfterstateWire a)[k]! = (nvAfterstateHeader a)[k]! := by
  have hdef : nvAfterstateWire a = nvFrontierLoopSpec a.next_frontier (nvAfterstateHeader a) 0 := by
    unfold nvAfterstateWire; rfl
  rw [hdef]
  exact nv_frontier_loop_before a.next_frontier (nvAfterstateHeader a) 0 k hk

attribute [local irreducible] nvAfterstateHeader nvFrontierPut nvAfterstateWire

/-! ### `decode_afterstate_frontier_v1` and `decode_pool_v1_pair_verified_afterstate_v1` -/

private theorem nv_afterstate_exact32 (b : Array U8 32#usize) :
    exact 32#usize (Array.to_slice b) = .ok (.Ok b) := by
  have hb : b.val.length = 32 := by have := b.property; scalar_tac
  simp [exact, core.array.TryFromArrayCopySlice.try_from, Array.to_slice, hb]

private theorem nv_frontier_block_read (a : PoolV1PairVerifiedAfterstateV1)
    (i : Usize) (hi : i.val < 20) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice (nvAfterstateWire a))
      { start := Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i),
        «end» := Usize.wrapping_add
          (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize } =
      .ok (Array.to_slice (nvDigestBytes (nvFrontierAt a.next_frontier ⟨i.val, hi⟩))) := by
  obtain ⟨hm, ha, he, _⟩ := nv_frontier_indices i hi
  have hb : (nvAfterstateWire a).val.length = 688 := by
    have := (nvAfterstateWire a).property; scalar_tac
  have hend : 80 + 32 * i.val ≤ 688 := by omega
  have hguard :
      Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i) ≤
        Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize ∧
      (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val ≤ 688 := by
    simp only [UScalar.le_equiv, ha, he]; omega
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Array.to_slice, Slice.length, Slice.from_val, hb, hend, hguard,
    UScalar.le_equiv, ha, he, and_true, true_and, ↓reduceIte]
  apply congrArg Result.ok
  apply Slice.ext
  have hdef : nvAfterstateWire a = nvFrontierLoopSpec a.next_frontier (nvAfterstateHeader a) 0 := by
    unfold nvAfterstateWire; rfl
  rw [hdef]
  simpa only [Slice.from_val] using
    nv_frontier_loop_block a.next_frontier (nvAfterstateHeader a) ⟨i.val, hi⟩

private theorem nv_decode_frontier_step (a : PoolV1PairVerifiedAfterstateV1)
    (state : Array (Array U32 8#usize) 20#usize) (i : Usize) (hi : i.val < 20)
    (hc : ∀ x ∈ (nvFrontierAt a.next_frontier ⟨i.val, hi⟩).val, CanonM31 x) :
    decode_afterstate_frontier_v1_loop.body (Array.to_slice (nvAfterstateWire a)) state i =
      .ok (.cont (Aeneas.Std.Array.set state i (nvFrontierAt a.next_frontier ⟨i.val, hi⟩),
        Usize.wrapping_add i 1#usize)) := by
  have hlt' : i < aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH := by
    simpa only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH,
      UScalar.lt_equiv, UScalar.ofNatCore_val_eq] using hi
  have hs : state.val.length = 20 := by have := state.property; scalar_tac
  have hu : Array.update state i (nvFrontierAt a.next_frontier ⟨i.val, hi⟩) =
      .ok (Aeneas.Std.Array.set state i (nvFrontierAt a.next_frontier ⟨i.val, hi⟩)) := by
    simp [Array.update, hs, hi]; rfl
  simp only [decode_afterstate_frontier_v1_loop.body, hlt', ↓reduceIte,
    Aeneas.Std.lift, bind_ok, nv_frontier_block_read a i hi,
    nv_afterstate_exact32, core.result.Result.Insts.CoreOpsTry.branch,
    nv_decode_digest_canonical _ hc, core.result.Result.map_err, hu]

private theorem nv_decode_frontier_loop (a : PoolV1PairVerifiedAfterstateV1)
    (hc : ∀ j : Fin 20, ∀ x ∈ (nvFrontierAt a.next_frontier j).val, CanonM31 x)
    (state : Array (Array U32 8#usize) 20#usize) (i : Usize) (hi : i.val ≤ 20)
    (hp : ∀ j : Fin 20, j.val < i.val → state[j.val]! = a.next_frontier[j.val]!) :
    decode_afterstate_frontier_v1_loop (Array.to_slice (nvAfterstateWire a)) state i =
      .ok (.Ok a.next_frontier) := by
  have hs : state.val.length = 20 := by have := state.property; scalar_tac
  have ha : a.next_frontier.val.length = 20 := by have := a.next_frontier.property; scalar_tac
  by_cases hlt : i.val < 20
  · have _hn := (nv_frontier_indices i hlt).2.2.2
    unfold decode_afterstate_frontier_v1_loop
    rewrite [loop.eq_1]
    dsimp only
    rw [nv_decode_frontier_step a state i hlt (hc ⟨i.val, hlt⟩), bind_ok]
    change decode_afterstate_frontier_v1_loop (Array.to_slice (nvAfterstateWire a))
      (Aeneas.Std.Array.set state i (nvFrontierAt a.next_frontier ⟨i.val, hlt⟩))
      (Usize.wrapping_add i 1#usize) = _
    apply nv_decode_frontier_loop a hc _ _ (by omega)
    intro j hj
    by_cases he : i.val = j.val
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨he, by change j.val < state.val.length; omega⟩]
      unfold nvFrontierAt
      simp only [Array.getElem!_Nat_eq]
      have hja : j.val < a.next_frontier.val.length := by omega
      simpa only [he, getElem!_pos, hja]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ he]
      exact hp j (by omega)
  · have heq : state = a.next_frontier := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem
      · rw [hs, ha]
      · intro j hj hj2
        have he := hp ⟨j, by omega⟩ (by omega)
        simpa only [Array.getElem!_Nat_eq, getElem!_pos, hj, hj2] using he
    subst state
    have hfalse : ¬ i < aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH := by
      simpa only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH,
        UScalar.lt_equiv, UScalar.ofNatCore_val_eq] using hlt
    unfold decode_afterstate_frontier_v1_loop
    rewrite [loop.eq_1]
    simp only [decode_afterstate_frontier_v1_loop.body, hfalse, ↓reduceIte, bind_ok]
termination_by 20 - i.val
decreasing_by
  have _hn := (nv_frontier_indices i hlt).2.2.2
  omega

private theorem nv_decode_frontier (a : PoolV1PairVerifiedAfterstateV1)
    (hc : ∀ j : Fin 20, ∀ x ∈ (nvFrontierAt a.next_frontier j).val, CanonM31 x) :
    decode_afterstate_frontier_v1 (Array.to_slice (nvAfterstateWire a)) =
      .ok (.Ok a.next_frontier) := by
  unfold decode_afterstate_frontier_v1
  exact nv_decode_frontier_loop a hc _ 0#usize (by scalar_tac) (fun j hj => by scalar_tac)

private theorem byte_slice_ne_trait_self_after (a : Slice U8) :
    core.cmp.PartialEq.ne.trait_default
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a a = .ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Slice.Insts.CoreCmpPartialEqSlice, byte_slice_eq_nv, bind_tc_eq]

theorem nv_decode_afterstate_general (a : PoolV1PairVerifiedAfterstateV1)
    (hv : validate_verified_afterstate a = .ok (.Ok ()))
    (hroot : ∀ x ∈ a.next_root.val, CanonM31 x)
    (hfront : ∀ j : Fin 20, ∀ x ∈ (nvFrontierAt a.next_frontier j).val, CanonM31 x) :
    decode_pool_v1_pair_verified_afterstate_v1 (Array.to_slice (nvAfterstateWire a)) =
      .ok (.Ok a) := by
  have hw : (nvAfterstateWire a).val.length = 688 := by
    have := (nvAfterstateWire a).property; scalar_tac
  have hlen : Slice.len (Array.to_slice (nvAfterstateWire a)) = 688#usize := by
    apply UScalar.val_eq_imp; simpa [Array.to_slice, Slice.len, Slice.length] using hw
  have hi : (core.num.U64.to_le_bytes a.next_pair_index).val.length = 8 := by
    have := (core.num.U64.to_le_bytes a.next_pair_index).property; scalar_tac
  have hr : (nvDigestBytes a.next_root).val.length = 32 := by
    have := (nvDigestBytes a.next_root).property; scalar_tac
  have h_magic : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice (nvAfterstateWire a)) { «end» := 4#usize } =
      .ok (Array.to_slice POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC) := by
    apply slice_range_to_arr (Array.to_slice (nvAfterstateWire a)) 4#usize
      POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC (by simp only [Array.to_slice, Slice.from_val, hw]; decide)
    apply List.ext_getElem
    · simp only [Array.to_slice, Slice.from_val, List.length_take, hw,
        POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC, Array.make, Array.from_val,
        List.length_cons, List.length_nil]; decide
    · intro k hk1 hk2
      have hk : k < 4 := by
        simp only [POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC, Array.make, Array.from_val,
          List.length_cons, List.length_nil] at hk2; exact hk2
      simp only [Array.to_slice, Slice.from_val, List.getElem_take]
      have h1 := (nv_wire_get_lt48 a k (by omega)).trans (nv_header_get_lt4 a k hk)
      rw [Array.getElem!_Nat_eq, getElem!_pos _ _ (by omega)] at h1
      rw [h1]
      interval_cases k <;> simp [POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC, Array.make]
  have h_byte47 : ∀ (i : Usize) (h1 : 4 ≤ i.val) (h2 : i.val < 8),
      Slice.index_usize (Array.to_slice (nvAfterstateWire a)) i = .ok 1#u8 := by
    intro i h1 h2
    apply slice_index_usize_nv
    have hg := (nv_wire_get_lt48 a i.val (by omega)).trans (nv_header_get_4_7 a i.val h1 h2)
    rw [Array.getElem!_Nat_eq, getElem!_pos _ _ (by omega)] at hg
    simp only [Array.to_slice, Slice.from_val, List.getElem?_eq_getElem (by omega : i.val < (nvAfterstateWire a).val.length), hg]
  have h_i4 : Slice.index_usize (Array.to_slice (nvAfterstateWire a)) 4#usize =
      .ok POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION := by
    simpa only [POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION] using h_byte47 4#usize (by decide) (by decide)
  have h_i5 : Slice.index_usize (Array.to_slice (nvAfterstateWire a)) 5#usize =
      .ok aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION := by
    simpa only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION] using
      h_byte47 5#usize (by decide) (by decide)
  have h_i6 : Slice.index_usize (Array.to_slice (nvAfterstateWire a)) 6#usize =
      .ok aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION := by
    simpa only [aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION] using
      h_byte47 6#usize (by decide) (by decide)
  have h_i7 : Slice.index_usize (Array.to_slice (nvAfterstateWire a)) 7#usize = .ok 1#u8 :=
    h_byte47 7#usize (by decide) (by decide)
  have h_idx : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice (nvAfterstateWire a)) { start := 8#usize, «end» := 16#usize } =
      .ok (Array.to_slice (core.num.U64.to_le_bytes a.next_pair_index)) := by
    apply slice_range_arr (Array.to_slice (nvAfterstateWire a)) 8#usize 16#usize _
      (by decide) (by simp only [Array.to_slice, Slice.from_val, hw]; decide)
    apply List.ext_getElem
    · simp only [Array.to_slice, Slice.from_val, List.slice, List.length_take, List.length_drop, hw, hi]; decide
    · intro m hm1 hm2
      have hm : m < 8 := by rw [hi] at hm2; exact hm2
      simp only [Array.to_slice, Slice.from_val, List.slice, List.getElem_take, List.getElem_drop,
        UScalar.ofNatCore_val_eq]
      have h1 := (nv_wire_get_lt48 a (8 + m) (by omega)).trans (nv_header_get_8_16 a (8 + m) (by omega) (by omega))
      rw [Array.getElem!_Nat_eq, getElem!_pos _ _ (by omega),
        getElem!_pos _ _ (by rw [hi]; omega)] at h1
      simpa only [Nat.add_sub_cancel_left] using h1
  have h_root : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice (nvAfterstateWire a)) { start := 16#usize, «end» := 48#usize } =
      .ok (Array.to_slice (nvDigestBytes a.next_root)) := by
    apply slice_range_arr (Array.to_slice (nvAfterstateWire a)) 16#usize 48#usize _
      (by decide) (by simp only [Array.to_slice, Slice.from_val, hw]; decide)
    apply List.ext_getElem
    · simp only [Array.to_slice, Slice.from_val, List.slice, List.length_take, List.length_drop, hw, hr]; decide
    · intro m hm1 hm2
      have hm : m < 32 := by rw [hr] at hm2; exact hm2
      simp only [Array.to_slice, Slice.from_val, List.slice, List.getElem_take, List.getElem_drop,
        UScalar.ofNatCore_val_eq]
      have h1 := (nv_wire_get_lt48 a (16 + m) (by omega)).trans (nv_header_get_16_48 a (16 + m) (by omega) (by omega))
      rw [Array.getElem!_Nat_eq, getElem!_pos _ _ (by omega),
        getElem!_pos _ _ (by rw [hr]; omega)] at h1
      simpa only [Nat.add_sub_cancel_left] using h1
  have h_magic_full : core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
      POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC { start := 0#usize, «end» := 4#usize } =
      .ok (Array.to_slice POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC) := by
    simp [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
      Array.to_slice, Slice.length, List.slice, POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC, Array.make]
  have h_exact8 : exact 8#usize (Array.to_slice (core.num.U64.to_le_bytes a.next_pair_index)) =
      .ok (.Ok (core.num.U64.to_le_bytes a.next_pair_index)) := by
    simp [exact, core.array.TryFromArrayCopySlice.try_from, Array.to_slice, hi]
  unfold decode_pool_v1_pair_verified_afterstate_v1
  rw [nv_afterstate_bytes_eq]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    h_magic, h_magic_full, h_i4, h_i5, h_i6, h_i7, h_idx, h_root,
    byte_slice_ne_trait_self_after,
    h_exact8, nv_afterstate_exact32, nv_u64_bytes_roundtrip,
    nv_decode_digest_canonical _ hroot, nv_decode_frontier a hfront,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, Aeneas.Std.lift, hv]

theorem nv_decode_afterstate (d : HonestSpend.Data) :
    decode_pool_v1_pair_verified_afterstate_v1
      (Array.to_slice (nvAfterstateWire (nvAfterstate d))) =
      .ok (.Ok (nvAfterstate d)) :=
  nv_decode_afterstate_general (nvAfterstate d) (nv_validate_afterstate d)
    (digestOf_mem_canon (HonestSpend.statement d).nextRoot)
    (fun j => nvNextFrontierRust_canon d ⟨j.val, by have := j.isLt; scalar_tac⟩)

#check @nv_encode_afterstate
#check @nv_decode_afterstate
#print axioms nv_encode_afterstate
#print axioms nv_decode_afterstate
end AspisBlitzRustNV
end
