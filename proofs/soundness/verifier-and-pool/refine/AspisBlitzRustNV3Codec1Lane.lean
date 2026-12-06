import AspisBlitzRustNV2Statement

/-! Codec 1 (JOB nonvac2): Canonical digest encoding + `pool_v1_pair_forest_output_lane_v1`
for abstract `d : HonestSpend.Data`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1
open AspisRefine AspisRefine.Semantic
open aspis_statement.atomic_statement
open aspis_statement.pool_v1.pair_forest_accounts
attribute [local instance] Classical.propDecidable

private theorem spec_res_c1 {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

theorem nv_u32_bytes_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  apply UScalar.val_eq_imp
  change ((BitVec.fromLEBytes
    ((core.num.U32.to_le_bytes x).val.map U8.bv)).cast (by simp)).toNat = x.val
  rw [BitVec.toNat_cast]
  unfold core.num.U32.to_le_bytes
  rw [Array.from_val]
  have hm : ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv) = x.bv.toLEBytes := by
    simp only [List.map_map]
    exact List.map_id _
  change (BitVec.fromLEBytes ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv)).toNat = x.val
  rw [hm, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]
  exact U32.bv_toNat x

theorem nv_u64_bytes_roundtrip (x : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
  apply UScalar.val_eq_imp
  change ((BitVec.fromLEBytes
    ((core.num.U64.to_le_bytes x).val.map U8.bv)).cast (by simp)).toNat = x.val
  rw [BitVec.toNat_cast]
  unfold core.num.U64.to_le_bytes
  rw [Array.from_val]
  have hm : ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv) = x.bv.toLEBytes := by
    simp only [List.map_map]
    exact List.map_id _
  change (BitVec.fromLEBytes ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv)).toNat = x.val
  rw [hm, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]
  exact U64.bv_toNat x

def nvDigestAt (a : Array U32 8#usize) (i : Fin 8) : U32 :=
  a.val[i.val]'(by have := a.property; scalar_tac)

def nvDigestBytes (a : Array U32 8#usize) : Array U8 32#usize :=
  Array.from (([nvDigestAt a 0, nvDigestAt a 1, nvDigestAt a 2, nvDigestAt a 3,
    nvDigestAt a 4, nvDigestAt a 5, nvDigestAt a 6, nvDigestAt a 7].map
    (fun x => (core.num.U32.to_le_bytes x).val)).flatten)
    (by simp [core.num.U32.to_le_bytes])

private def nvDigestIter (a : Array U32 8#usize) (i : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32) :=
  ⟨⟨Array.to_slice a, i.val⟩, i⟩

private def nvDigestPut (bytes : Array U8 32#usize) (i : Nat) (x : U32) : Array U8 32#usize :=
  Array.from (List.setSlice! bytes.val (4 * i) (core.num.U32.to_le_bytes x).val) (by simp)

private theorem nv_digest_indices (i : Usize) (h : i.val < 8) :
    (Usize.wrapping_mul i 4#usize).val = 4 * i.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul i 4#usize) 4#usize).val = 4 * i.val + 4 ∧
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  have hs : 32 < Usize.size := by simpa using (32#usize).hSize
  have hm : i.val * 4 < Usize.size := by omega
  have ha : 4 * i.val + 4 < Usize.size := by omega
  have hi : i.val + 1 < Usize.size := by omega
  have he : (Usize.wrapping_mul i 4#usize).val = 4 * i.val := by
    rw [Usize.wrapping_mul_val_eq]
    simpa [Nat.mul_comm] using Nat.mod_eq_of_lt hm
  refine ⟨he, ?_, ?_⟩
  · rw [Usize.wrapping_add_val_eq, he]
    simpa using Nat.mod_eq_of_lt ha
  · rw [Usize.wrapping_add_val_eq]
    simpa using Nat.mod_eq_of_lt hi

private theorem nv_usize_wadd_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    Usize.wrapping_add a b = c := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_add_val_eq, h, Nat.mod_eq_of_lt c.hSize]

private theorem nv_digest_encode_step (a : Array U32 8#usize) (bytes : Array U8 32#usize)
    (i : Usize) (hi : i.val < 8) :
    encode_digest_canonical_loop.body (nvDigestIter a i) bytes =
      .ok (.cont (nvDigestIter a (Usize.wrapping_add i 1#usize),
        nvDigestPut bytes i.val (a.val[i.val]'(by have := a.property; scalar_tac)))) := by
  obtain ⟨hm, ha, hn⟩ := nv_digest_indices i hi
  have hl : a.val.length = 8 := by have := a.property; scalar_tac
  have hb : bytes.val.length = 32 := by have := bytes.property; scalar_tac
  have hs : (i + 1#usize : Result Usize) = .ok (Usize.wrapping_add i 1#usize) := by
    change UScalar.add i 1#usize = _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    have hh := (Usize.wrapping_add i 1#usize).hBounds
    rw [hn] at hh
    change i.val + 1 < 2 ^ System.Platform.numBits at hh
    simp [hh, Result.ofOption]
    congr 1
    simpa only [Usize.wrapping_add_val_eq, UScalar.bv_toNat, UScalar.size_def] using hn.symm
  have hsize : 32 < Usize.size := by simpa using (32#usize).hSize
  have hm' : i.val * 4 % Usize.size = 4 * i.val := by
    rw [Nat.mod_eq_of_lt (by omega : i.val * 4 < Usize.size)]; omega
  have ha' : (i.val * 4 + 4) % Usize.size = 4 * i.val + 4 := by
    rw [Nat.mod_eq_of_lt (by omega : i.val * 4 + 4 < Usize.size)]; omega
  have hrem : 4 ≤ 32 - 4 * i.val := by omega
  have hend : 4 * i.val + 4 ≤ 32 := by omega
  simp [encode_digest_canonical_loop.body, nvDigestIter,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, core.iter.traits.iterator.IteratorSliceIter,
    hs, hn, hm, ha, hm', ha', hl, hb, hi, hend, hrem,
    bind_ok, Aeneas.Std.lift, Array.to_slice, Slice.len, Slice.length,
    aspis_core.field.M31.to_le_bytes,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice, Array.from_slice,
    List.slice, nvDigestPut, Nat.min_eq_left hend, Nat.min_eq_left hrem]
  <;> rfl

private theorem nv_word_bytes_len (w : U32) : (core.num.U32.to_le_bytes w).val.length = 4 := by
  have := (core.num.U32.to_le_bytes w).property; scalar_tac

private theorem setSlice_prefix {α : Type} (pre rem w : List α) (k : Nat)
    (hk : pre.length = k) (hw : w.length ≤ rem.length) :
    (pre ++ rem).setSlice! k w = (pre ++ w) ++ rem.drop w.length := by
  simp only [List.setSlice!, List.length_append, ← hk, Nat.add_sub_cancel_left,
    Nat.min_eq_left hw, List.take_append_of_le_length (Nat.le_refl _), List.take_length,
    List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right pre.length w.length),
    List.nil_append, List.append_assoc]

private theorem nvDigestPut_val (b : Array U8 32#usize) (i : Nat) (x : U32) :
    (nvDigestPut b i x).val = List.setSlice! b.val (4 * i) (core.num.U32.to_le_bytes x).val :=
  Array.from_val _ _

private theorem setSlice_overwrite32 {α : Type} (b0 w0 w1 w2 w3 w4 w5 w6 w7 : List α)
    (hb : b0.length = 32)
    (h0 : w0.length = 4) (h1 : w1.length = 4) (h2 : w2.length = 4) (h3 : w3.length = 4)
    (h4 : w4.length = 4) (h5 : w5.length = 4) (h6 : w6.length = 4) (h7 : w7.length = 4) :
    ((((((((b0.setSlice! 0 w0).setSlice! 4 w1).setSlice! 8 w2).setSlice! 12 w3).setSlice! 16 w4).setSlice! 20 w5).setSlice! 24 w6).setSlice! 28 w7) =
    w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 := by
  have s0 : b0.setSlice! 0 w0 = w0 ++ b0.drop 4 := by
    simpa [h0] using setSlice_prefix [] b0 w0 0 rfl (by omega)
  rw [s0]
  rw [setSlice_prefix w0 (b0.drop 4) w1 4 h0 (by rw [List.length_drop]; omega), h1, List.drop_drop]
  rw [setSlice_prefix (w0 ++ w1) (b0.drop 8) w2 8 (by simp [h0, h1]) (by rw [List.length_drop]; omega), h2, List.drop_drop]
  rw [setSlice_prefix (w0 ++ w1 ++ w2) (b0.drop 12) w3 12 (by simp [h0, h1, h2]) (by rw [List.length_drop]; omega), h3, List.drop_drop]
  rw [setSlice_prefix (w0 ++ w1 ++ w2 ++ w3) (b0.drop 16) w4 16 (by simp [h0, h1, h2, h3]) (by rw [List.length_drop]; omega), h4, List.drop_drop]
  rw [setSlice_prefix (w0 ++ w1 ++ w2 ++ w3 ++ w4) (b0.drop 20) w5 20 (by simp [h0, h1, h2, h3, h4]) (by rw [List.length_drop]; omega), h5, List.drop_drop]
  rw [setSlice_prefix (w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5) (b0.drop 24) w6 24 (by simp [h0, h1, h2, h3, h4, h5]) (by rw [List.length_drop]; omega), h6, List.drop_drop]
  rw [setSlice_prefix (w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6) (b0.drop 28) w7 28 (by simp [h0, h1, h2, h3, h4, h5, h6]) (by rw [List.length_drop]; omega), h7, List.drop_drop]
  rw [List.drop_of_length_le (by omega), List.append_nil]

theorem nv_encode_digest_canonical (a : Array U32 8#usize) :
    encode_digest_canonical a = .ok (nvDigestBytes a) := by
  have hloop : encode_digest_canonical a =
      .ok (nvDigestPut (nvDigestPut (nvDigestPut (nvDigestPut (nvDigestPut (nvDigestPut
        (nvDigestPut (nvDigestPut (Array.repeat 32#usize 0#u8) 0 (nvDigestAt a 0))
          1 (nvDigestAt a 1)) 2 (nvDigestAt a 2)) 3 (nvDigestAt a 3))
          4 (nvDigestAt a 4)) 5 (nvDigestAt a 5)) 6 (nvDigestAt a 6)) 7 (nvDigestAt a 7)) := by
    unfold encode_digest_canonical
    simp only [Array.to_slice, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, Aeneas.Std.lift, bind_ok]
    change encode_digest_canonical_loop (nvDigestIter a 0#usize) _ = _
    unfold encode_digest_canonical_loop
    rw [loop.eq_1]; dsimp only; rw [nv_digest_encode_step _ _ 0#usize (by scalar_tac)]; simp only [bind_ok]
    rw [nv_usize_wadd_eq 0#usize 1#usize 1#usize (by scalar_tac)]
    rw [loop.eq_1]; dsimp only; rw [nv_digest_encode_step _ _ 1#usize (by scalar_tac)]; simp only [bind_ok]
    rw [nv_usize_wadd_eq 1#usize 1#usize 2#usize (by scalar_tac)]
    rw [loop.eq_1]; dsimp only; rw [nv_digest_encode_step _ _ 2#usize (by scalar_tac)]; simp only [bind_ok]
    rw [nv_usize_wadd_eq 2#usize 1#usize 3#usize (by scalar_tac)]
    rw [loop.eq_1]; dsimp only; rw [nv_digest_encode_step _ _ 3#usize (by scalar_tac)]; simp only [bind_ok]
    rw [nv_usize_wadd_eq 3#usize 1#usize 4#usize (by scalar_tac)]
    rw [loop.eq_1]; dsimp only; rw [nv_digest_encode_step _ _ 4#usize (by scalar_tac)]; simp only [bind_ok]
    rw [nv_usize_wadd_eq 4#usize 1#usize 5#usize (by scalar_tac)]
    rw [loop.eq_1]; dsimp only; rw [nv_digest_encode_step _ _ 5#usize (by scalar_tac)]; simp only [bind_ok]
    rw [nv_usize_wadd_eq 5#usize 1#usize 6#usize (by scalar_tac)]
    rw [loop.eq_1]; dsimp only; rw [nv_digest_encode_step _ _ 6#usize (by scalar_tac)]; simp only [bind_ok]
    rw [nv_usize_wadd_eq 6#usize 1#usize 7#usize (by scalar_tac)]
    rw [loop.eq_1]; dsimp only; rw [nv_digest_encode_step _ _ 7#usize (by scalar_tac)]; simp only [bind_ok]
    rw [nv_usize_wadd_eq 7#usize 1#usize 8#usize (by scalar_tac)]
    rw [loop.eq_1]; dsimp only
    have hl : a.val.length = 8 := by have := a.property; scalar_tac
    simp [encode_digest_canonical_loop.body, nvDigestIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, Slice.len, hl,
      nvDigestAt]
  rw [hloop]
  apply congrArg Result.ok
  apply Aeneas.Std.Array.ext
  generalize hb0_eq : Array.repeat 32#usize 0#u8 = b0
  have hb0 : b0.val.length = 32 := by have := b0.property; scalar_tac
  clear hb0_eq
  simp only [nvDigestPut_val]
  rw [setSlice_overwrite32 _ _ _ _ _ _ _ _ _ hb0
    (nv_word_bytes_len _) (nv_word_bytes_len _) (nv_word_bytes_len _) (nv_word_bytes_len _)
    (nv_word_bytes_len _) (nv_word_bytes_len _) (nv_word_bytes_len _) (nv_word_bytes_len _)]
  simp only [nvDigestBytes, Array.from_val, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem nv_canon_loop (a : Array U32 8#usize)
    (hc : ∀ x ∈ a.val, CanonM31 x) (i : Usize) (hi : i.val ≤ 8) :
    digest_is_canonical_loop a i ⦃ fun b => b = true ⦄ := by
  have nextval : ∀ j : Usize, j.val < 8 → (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
    fun j hj => (nv_digest_indices j hj).2.2
  unfold digest_is_canonical_loop
  apply loop.spec_decr_nat (fun j => 8 - j.val) (fun j : Usize => j.val ≤ 8)
    (fun b => b = true)
  · intro j hj
    unfold digest_is_canonical_loop.body aspis_core.field.P
    step*
    all_goals
      (try simp_all [Array.to_slice, Slice.len])
    all_goals
      (try
        have hlt : j.val < a.val.length := by have := a.property; scalar_tac
        have hcan := hc _ (List.getElem_mem hlt)
        change (a.val[j.val]'hlt).val < 2147483647 at hcan
        scalar_tac)
    all_goals (try rw [nextval _ (by omega)]; scalar_tac)
  · exact hi

theorem nv_digest_is_canonical (a : Array U32 8#usize)
    (hc : ∀ x ∈ a.val, CanonM31 x) :
    digest_is_canonical a = .ok true := by
  obtain ⟨b, he, rfl⟩ := spec_res_c1 (nv_canon_loop a hc 0#usize (by scalar_tac))
  exact he

private theorem u32_to_le_byte0_opt (w : U32) :
    (core.num.U32.to_le_bytes w).val[0]? =
      some (U8.ofNatCore (w.val % 256) (by change _ < 2 ^ 8; omega)) := by
  simp only [core.num.U32.to_le_bytes, Array.from_val]
  change ((w.bv : BitVec 32).toLEBytes.map (@UScalar.mk .U8))[0]? = _
  rw [BitVec.toLEBytes]
  simp only [gt_iff_lt, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.map_cons, List.getElem?_cons_zero]
  apply congrArg some
  apply UScalar.val_eq_imp
  change (w.bv.truncate 8).toNat = w.val % 256
  simp [U32.bv_toNat]

private theorem nvDigestAt_digestOf (dg : R0P.Digest HonestSpend.M31) (i : Fin 8) :
    (nvDigestAt (digestOf dg) i).val = (dg i).val := by
  simp only [nvDigestAt, digestOf, Array.from_val, List.getElem_ofFn]
  rfl

theorem nv_output_lane_ok_of_digest (dg : R0P.Digest HonestSpend.M31) :
    pool_v1_pair_forest_output_lane_v1 (digestOf dg) =
      .ok (.Ok (U8.ofNatCore ((dg 0).val % 8) (by change _ < 2 ^ 8; omega))) := by
  have hc : ∀ x ∈ (digestOf dg).val, CanonM31 x := digestOf_mem_canon dg
  have hcan := nv_digest_is_canonical (digestOf dg) hc
  have henc := nv_encode_digest_canonical (digestOf dg)
  obtain ⟨byte, hbyte, hp⟩ := spec_res_c1
    (Array.index_usize_spec (nvDigestBytes (digestOf dg)) 0#usize (by scalar_tac))
  have hfirst : first_canonical_byte (digestOf dg) = .ok byte := by
    unfold first_canonical_byte
    rw [henc]
    simp only [bind_ok, hbyte]
  have hbyte_val : byte.val = (dg 0).val % 256 := by
    have hlt0 : 0 < (nvDigestBytes (digestOf dg)).val.length := by
      have := (nvDigestBytes (digestOf dg)).property; scalar_tac
    have hopt : (nvDigestBytes (digestOf dg)).val[0]? = some byte := by
      rw [List.getElem?_eq_getElem hlt0]
      congr 1
      exact hp.symm
    have hopt2 : (nvDigestBytes (digestOf dg)).val[0]? =
        (core.num.U32.to_le_bytes (nvDigestAt (digestOf dg) 0)).val[0]? := by
      simp only [nvDigestBytes, Array.from_val, List.map_cons, List.flatten_cons]
      rw [List.getElem?_append_left (by rw [nv_word_bytes_len]; omega)]
    rw [hopt2, u32_to_le_byte0_opt] at hopt
    have hbe := Option.some.inj hopt
    rw [← hbe]
    change (nvDigestAt (digestOf dg) 0).val % 256 = (dg 0).val % 256
    rw [nvDigestAt_digestOf]
  have hval : byte &&& 7#u8 = U8.ofNatCore ((dg 0).val % 8) (by change _ < 2 ^ 8; omega) := by
    apply UScalar.val_eq_imp
    change (byte.val &&& 7) = (dg 0).val % 8
    rw [hbyte_val]
    have hland : ((dg 0).val % 256) &&& 7 = ((dg 0).val % 256) % 8 := by
      change ((dg 0).val % 256) &&& (2 ^ 3 - 1) = ((dg 0).val % 256) % (2 ^ 3)
      exact Nat.and_two_pow_sub_one_eq_mod ((dg 0).val % 256) 3
    rw [hland]
    omega
  unfold pool_v1_pair_forest_output_lane_v1
  rw [hcan]
  simp only [bind_ok, ite_true, hfirst, Aeneas.Std.lift, hval]

theorem nv_output_lane_ok (d : HonestSpend.Data) :
    pool_v1_pair_forest_output_lane_v1 (digestOf (HonestSpend.statement d).nullifier) =
      .ok (.Ok (nvOutputLane d)) :=
  nv_output_lane_ok_of_digest (HonestSpend.statement d).nullifier

#check @nv_output_lane_ok
#print axioms nv_output_lane_ok
end AspisBlitzRustNV
end
