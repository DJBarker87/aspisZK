import AspisBlitzRustNV3Codec5AfterEnc

/-! Codec 6 (JOB nv3a): `validate_pool_v1_pair_live_snapshot_v1`,
`encode_pool_v1_pair_live_snapshot_v1` (800 bytes), and
`encode_pool_v1_pair_late_public_statement_v1` (1520 bytes)
on abstract `d : HonestSpend.Data`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1
open AspisRefine AspisRefine.Semantic
open aspis_statement.atomic_statement
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_terminal
attribute [local instance] Classical.propDecidable

/-! ### Constants and `validate_pool_v1_pair_live_snapshot_v1` -/

theorem nv_late_bytes_eq :
    POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES = .ok 1520#usize := by
  unfold POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES
    POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_HEADER_BYTES POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES
  rw [AspisRefine.Parser.usize_add_result 32#usize 800#usize 832#usize (by decide)]
  simp only [bind_ok, nv_afterstate_bytes_eq]
  exact AspisRefine.Parser.usize_add_result 832#usize 688#usize 1520#usize (by decide)

private theorem nv_emptyRoot20Rust_canon : ∀ x ∈ emptyRoot20Rust.val, CanonM31 x := by
  intro x hx
  unfold emptyRoot20Rust at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj8 : j < 8 := by
    have hp := (Semantic.arrayAt
      aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
      ⟨20, by scalar_tac⟩).property
    have h8 : (8#usize).val = 8 := by scalar_tac
    omega
  exact (semB_empty_table ⟨20, by omega⟩ ⟨j, hj8⟩).1

private theorem nv_validate_live_snapshot_loop (f : Array (Array U32 8#usize) 20#usize)
    (hc : ∀ j : Fin 20, ∀ x ∈ (nvFrontierAt f j).val, CanonM31 x)
    (i : Usize) (hi : i.val ≤ 20) :
    validate_pool_v1_pair_live_snapshot_v1_loop f i = .ok (.Ok ()) := by
  have hl : f.val.length = 20 := by have := f.property; scalar_tac
  have hlen : Slice.len (Array.to_slice f) = 20#usize := by
    apply UScalar.val_eq_imp
    simp [Array.to_slice, Slice.len, hl]
  by_cases hlt : i.val < 20
  · have hlt' : i < 20#usize := by simpa only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq] using hlt
    have hidx : Array.index_usize f i = .ok (nvFrontierAt f ⟨i.val, hlt⟩) := by
      simp [Array.index_usize, nvFrontierAt, hl, hlt]
    unfold validate_pool_v1_pair_live_snapshot_v1_loop
    rewrite [loop.eq_1]
    simp only [validate_pool_v1_pair_live_snapshot_v1_loop.body, Aeneas.Std.lift, bind_ok,
      hlen, hlt', ↓reduceIte, hidx, nv_profile_digest_is_canonical _ (hc ⟨i.val, hlt⟩)]
    have _hn := (nv_frontier_indices i hlt).2.2.2
    have hnext := nv_validate_live_snapshot_loop f hc (Usize.wrapping_add i 1#usize) (by omega)
    unfold validate_pool_v1_pair_live_snapshot_v1_loop at hnext
    simpa only [validate_pool_v1_pair_live_snapshot_v1_loop.body, Aeneas.Std.lift, bind_ok, hlen] using hnext
  · have hlt' : ¬ i < 20#usize := by simpa only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq] using hlt
    unfold validate_pool_v1_pair_live_snapshot_v1_loop
    rewrite [loop.eq_1]
    simp only [validate_pool_v1_pair_live_snapshot_v1_loop.body, Aeneas.Std.lift, bind_ok,
      hlen, hlt', ↓reduceIte]
termination_by 20 - i.val
decreasing_by
  have _hn := (nv_frontier_indices i hlt).2.2.2
  omega

theorem nv_validate_live_snapshot (d : HonestSpend.Data)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8) :
    validate_pool_v1_pair_live_snapshot_v1 (nvLiveSnapshot d) = .ok (.Ok ()) := by
  have hscan := nv_validate_live_snapshot_loop emptyRootsRust
    (fun j => emptyRootsRust_canon ⟨j.val, by have := j.isLt; scalar_tac⟩) 0#usize (by scalar_tac)
  have hbnd : ¬ (0#u64 ≥ 1048576#u64) := by decide
  unfold validate_pool_v1_pair_live_snapshot_v1 nvLiveSnapshot
  simp only [byte_array_eq_zero_false_nv _ hpool, byte_array_eq_zero_false_nv _ hdom,
    bind_ok, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    nv_pair_capacity_eq, hbnd,
    nv_profile_digest_is_canonical _ nv_emptyRoot20Rust_canon, hscan]

/-! ### `encode_pool_v1_pair_live_snapshot_v1` (800 bytes) -/

private def nvSnapshotPut (bytes : Slice U8) (hlen : bytes.val.length = 800)
    (i : Nat) (dg : Array U32 8#usize) : Slice U8 :=
  Array.to_slice (Array.make 800#usize (List.setSlice! bytes.val (160 + 32 * i) (nvDigestBytes dg).val)
    (by simp [hlen]))

private theorem nv_snapshot_indices (i : Usize) (h : i.val < 20) :
    (Usize.wrapping_mul 32#usize i).val = 32 * i.val ∧
    (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)).val = 160 + 32 * i.val ∧
    (Usize.wrapping_add (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val =
      192 + 32 * i.val ∧
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  have hs : 800 < UScalar.size .Usize := by
    simpa only [Usize.size, UScalar.size, UScalar.ofNatCore_val_eq] using (800#usize).hSize
  have hm : (Usize.wrapping_mul 32#usize i).val = 32 * i.val := by
    rw [Usize.wrapping_mul_val_eq]; simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have ha : (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)).val = 160 + 32 * i.val := by
    rw [Usize.wrapping_add_val_eq, hm]; simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hm, ha, ?_, ?_⟩
  · rw [Usize.wrapping_add_val_eq, ha]; simp only [UScalar.ofNatCore_val_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Usize.wrapping_add_val_eq]; simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by omega)

private theorem nv_snapshot_write_step (f : Array (Array U32 8#usize) 20#usize)
    (bytes : Slice U8) (hlen : bytes.val.length = 800) (i : Usize) (hi : i.val < 20) :
    encode_pool_v1_pair_live_snapshot_v1_loop.body (nvFrontierIter f i) bytes =
      .ok (.cont (nvFrontierIter f (Usize.wrapping_add i 1#usize),
        nvSnapshotPut bytes hlen i.val (nvFrontierAt f ⟨i.val, hi⟩))) := by
  obtain ⟨hm, ha, he, hn⟩ := nv_snapshot_indices i hi
  have hl : f.val.length = 20 := by have := f.property; scalar_tac
  have hs : (i + 1#usize : Result Usize) = .ok (Usize.wrapping_add i 1#usize) := by
    change UScalar.add i 1#usize = _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    have hh := (Usize.wrapping_add i 1#usize).hBounds
    rw [hn] at hh
    change i.val + 1 < 2 ^ System.Platform.numBits at hh
    simp [hh, Result.ofOption]
    congr 1
    simpa only [Usize.wrapping_add_val_eq, UScalar.bv_toNat, UScalar.size_def] using hn.symm
  have hsize : 800 < Usize.size := by simpa using (800#usize).hSize
  have hm' : (32 * i.val) % Usize.size = 32 * i.val := Nat.mod_eq_of_lt (by omega)
  have ha' : (160 + 32 * i.val) % Usize.size = 160 + 32 * i.val := Nat.mod_eq_of_lt (by omega)
  have he' : (160 + 32 * i.val + 32) % Usize.size = 192 + 32 * i.val := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hend : 192 + 32 * i.val ≤ 800 := by omega
  have hdiff : 192 + 32 * i.val - (160 + 32 * i.val) = 32 := by omega
  have hrem : 32 ≤ 800 - (160 + 32 * i.val) := by omega
  simp [encode_pool_v1_pair_live_snapshot_v1_loop.body, nvFrontierIter, nvFrontierAt,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,
    hs, hm, ha, he, hn, hl, hlen, hi, hend, hrem, hm', ha', he', hdiff,
    nv_encode_digest_canonical,
    Aeneas.Std.lift, Array.to_slice, Slice.len, Slice.length,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice, List.slice, nvSnapshotPut, Slice.eq_iff]

private theorem nv_snapshot_write_suffix (f : Array (Array U32 8#usize) 20#usize)
    (bytes : Slice U8) (hlen : bytes.val.length = 800) (i : Usize) (hi : i.val ≤ 20) :
    ∃ out, encode_pool_v1_pair_live_snapshot_v1_loop (nvFrontierIter f i) bytes = .ok out ∧
      out.val.length = 800 := by
  by_cases hlt : i.val < 20
  · have _hn := (nv_snapshot_indices i hlt).2.2.2
    have hlen' : (nvSnapshotPut bytes hlen i.val (nvFrontierAt f ⟨i.val, hlt⟩)).val.length = 800 := by
      unfold nvSnapshotPut; simp [hlen]
    obtain ⟨out, hrest, hout⟩ := nv_snapshot_write_suffix f _ hlen' (Usize.wrapping_add i 1#usize) (by omega)
    refine ⟨out, ?_, hout⟩
    unfold encode_pool_v1_pair_live_snapshot_v1_loop
    rw [loop.eq_1]
    dsimp only
    rw [nv_snapshot_write_step f bytes hlen i hlt, bind_ok]
    exact hrest
  · have heq : i.val = 20 := by omega
    have hl : f.val.length = 20 := by have := f.property; scalar_tac
    refine ⟨bytes, ?_, hlen⟩
    unfold encode_pool_v1_pair_live_snapshot_v1_loop
    rw [loop.eq_1]
    simp [encode_pool_v1_pair_live_snapshot_v1_loop.body, nvFrontierIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next,
      Array.to_slice, Slice.len, hl, heq]
termination_by 20 - i.val
decreasing_by
  have _hn := (nv_snapshot_indices i hlt).2.2.2
  omega

@[step] private theorem nv_snapshot_binding_spec :
    POOL_V1_PAIR_TREE_FORMAT_BINDING ⦃ fun _ => True ⦄ := by
  unfold POOL_V1_PAIR_TREE_FORMAT_BINDING POOL_V1_PAIR_TREE_DEPTH
    POOL_V1_PAIR_NOTE_DEPTH POOL_V1_PAIR_SECOND_SENTINEL_LANE
  step*
  all_goals (simp only [POOL_V1_PAIR_TREE_DEPTH]; scalar_tac)

@[step] private theorem nv_snapshot_write_spec (f : Array (Array U32 8#usize) 20#usize)
    (bytes : Slice U8) (hlen : bytes.val.length = 800) :
    encode_pool_v1_pair_live_snapshot_v1_loop ⟨⟨Array.to_slice f, 0⟩, 0#usize⟩ bytes
      ⦃ fun out => out.val.length = 800 ⦄ := by
  obtain ⟨out, he, hl⟩ := nv_snapshot_write_suffix f bytes hlen 0#usize (by scalar_tac)
  change encode_pool_v1_pair_live_snapshot_v1_loop (nvFrontierIter f 0#usize) bytes
    ⦃ fun out => out.val.length = 800 ⦄
  rw [he]
  simpa only [spec_ok] using hl

@[step] private theorem nv_encode_live_snapshot_spec (s : PoolV1PairLiveSnapshotV1)
    (output : Slice U8) (hlen : output.val.length = 800)
    (hval : validate_pool_v1_pair_live_snapshot_v1 s = .ok (.Ok ())) :
    encode_pool_v1_pair_live_snapshot_v1 s output
      ⦃ fun out => out.1 = .Ok () ∧ out.2.val.length = 800 ⦄ := by
  have len : Slice.len output = 800#usize := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using hlen
  unfold encode_pool_v1_pair_live_snapshot_v1
  simp only [len, POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hval, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.lift,
    nv_encode_digest_canonical,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  step*
  all_goals simp_all only [Slice.length, Array.length_eq, Array.length_to_slice,
    Slice.setSlice!_val, Slice.set_val_eq, List.length_setSlice!, List.length_set]
  all_goals scalar_tac

/-! ### `encode_pool_v1_pair_late_public_statement_v1` (1520 bytes) -/

private theorem nv_encode_late_statement_spec (d : HonestSpend.Data)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hOptEq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
      (some 1#u64) (some 1#u64) = .ok true)
    (output : Slice U8) (hlen : output.val.length = 1520) :
    encode_pool_v1_pair_late_public_statement_v1 (nvLaneTransition d) output
      ⦃ fun out => out.1 = .Ok () ∧ out.2.val.length = 1520 ⦄ := by
  have len : Slice.len output = 1520#usize := by
    apply UScalar.val_eq_imp; simpa [Slice.len, Slice.length] using hlen
  have hadd : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
  have hoff : Usize.wrapping_add 32#usize 800#usize = 832#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    have hs : 832 < UScalar.size .Usize := by
      simpa only [Usize.size, UScalar.size, UScalar.ofNatCore_val_eq] using (832#usize).hSize
    simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hlive : validate_pool_v1_pair_live_snapshot_v1 (nvLaneTransition d).live_snapshot = .ok (.Ok ()) :=
    nv_validate_live_snapshot d hpool hdom
  have hafter : encode_pool_v1_pair_verified_afterstate_v1 (nvLaneTransition d).candidate_afterstate =
      .ok (.Ok (nvAfterstateWire (nvAfterstate d))) := nv_encode_afterstate d
  have hbefore : (nvLaneTransition d).live_snapshot.next_pair_index = 0#u64 := rfl
  have hafter_idx : (nvLaneTransition d).candidate_afterstate.next_pair_index = 1#u64 := rfl
  unfold encode_pool_v1_pair_late_public_statement_v1
  simp only [len, nv_late_bytes_eq, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hbefore, hafter_idx,
    hadd, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, hOptEq,
    hafter, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    nv_afterstate_bytes_eq, POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_HEADER_BYTES,
    POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES, hoff, Aeneas.Std.lift,
    Bool.not_true, Bool.not_false]
  step*
  all_goals simp_all only [Slice.length, Array.length_eq, Array.length_to_slice,
    Slice.setSlice!_val, Slice.set_val_eq, List.length_setSlice!, List.length_set]
  all_goals try scalar_tac
  all_goals simp_all only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    Slice.length, Array.length_eq, Array.length_to_slice, Slice.setSlice!_val, Slice.set_val_eq,
    List.length_setSlice!, List.length_set]
  all_goals step*
  all_goals simp_all only [Slice.length, Array.length_eq, Array.length_to_slice, Slice.setSlice!_val,
    Slice.set_val_eq, List.length_setSlice!, List.length_set]
  all_goals scalar_tac

theorem nv_encode_late_statement (d : HonestSpend.Data)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hOptEq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
      (some 1#u64) (some 1#u64) = .ok true)
    (output : Slice U8) (hlen : output.val.length = 1520) :
    ∃ lateOut, encode_pool_v1_pair_late_public_statement_v1 (nvLaneTransition d) output =
      .ok (.Ok (), lateOut) ∧ lateOut.val.length = 1520 := by
  obtain ⟨⟨r, out⟩, he, hr, hl⟩ := spec_res_nv (nv_encode_late_statement_spec d hpool hdom hOptEq output hlen)
  subst hr
  exact ⟨out, he, hl⟩

theorem nv_encode_late_statement_zero (d : HonestSpend.Data)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hOptEq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
      (some 1#u64) (some 1#u64) = .ok true) :
    ∃ lateOut, encode_pool_v1_pair_late_public_statement_v1 (nvLaneTransition d)
      (Array.to_slice (Array.repeat 1520#usize 0#u8)) = .ok (.Ok (), lateOut) := by
  have hlen : (Array.to_slice (Array.repeat 1520#usize 0#u8)).val.length = 1520 := by
    have hp := (Array.repeat 1520#usize 0#u8).property
    simp only [Array.to_slice, Slice.from_val, hp, UScalar.ofNatCore_val_eq]
  obtain ⟨lateOut, he, _⟩ := nv_encode_late_statement d hpool hdom hOptEq _ hlen
  exact ⟨lateOut, he⟩

#check @nv_validate_live_snapshot
#check @nv_encode_late_statement
#check @nv_encode_late_statement_zero
#print axioms nv_validate_live_snapshot
#print axioms nv_encode_late_statement
#print axioms nv_encode_late_statement_zero
end AspisBlitzRustNV
end
