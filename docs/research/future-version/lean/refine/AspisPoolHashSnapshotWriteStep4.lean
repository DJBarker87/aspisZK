import AspisPoolHashShape4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment.Codecs AspisRefine.Pool

def snapshotPut4 (bytes : Slice U8) (length : bytes.val.length = 800) (i : Nat) (node : Digest12) : Slice U8 :=
  Array.to_slice (Array.make 800#usize (List.setSlice! bytes.val (160+32*i) (digestEncoderBytes node).val) (by simp [length]))

theorem snapshot_indices4 (i : Usize) (h : i.val < 20) :
    (Usize.wrapping_mul 32#usize i).val = 32*i.val ∧
    (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)).val = 160+32*i.val ∧
    (Usize.wrapping_add (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val = 192+32*i.val ∧
    (Usize.wrapping_add i 1#usize).val = i.val+1 := by
  have hs : 800 < UScalar.size .Usize := by simpa only [Usize.size,UScalar.size,UScalar.ofNatCore_val_eq] using (800#usize).hSize
  have hm : (Usize.wrapping_mul 32#usize i).val = 32*i.val := by
    rw [Usize.wrapping_mul_val_eq]
    simp only [UScalar.ofNatCore_val_eq]
    change (32*i.val) % UScalar.size .Usize = 32*i.val
    exact Nat.mod_eq_of_lt (by omega)
  have ha : (Usize.wrapping_add 160#usize (Usize.wrapping_mul 32#usize i)).val = 160+32*i.val := by
    rw [Usize.wrapping_add_val_eq,hm]
    simp only [UScalar.ofNatCore_val_eq]
    change (160+32*i.val) % UScalar.size .Usize = 160+32*i.val
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hm,ha,?_,?_⟩
  · rw [Usize.wrapping_add_val_eq,ha]
    simp only [UScalar.ofNatCore_val_eq]
    change (160+32*i.val+32) % UScalar.size .Usize = 192+32*i.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Usize.wrapping_add_val_eq]
    simp only [UScalar.ofNatCore_val_eq]
    change (i.val+1) % UScalar.size .Usize = i.val+1
    exact Nat.mod_eq_of_lt (by omega)


theorem snapshot_write_step4 (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Slice U8) (length : bytes.val.length = 800) (i : Usize) (hi : i.val < 20) :
    aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop.body (frontierIter a i) bytes =
      .ok (.cont (frontierIter a (Usize.wrapping_add i 1#usize),
        snapshotPut4 bytes length i.val (a.val[i.val]'(by have := a.property; scalar_tac)))) := by
  obtain ⟨hm,ha,he,hn⟩ := snapshot_indices4 i hi
  have hl : a.val.length = 20 := by have := a.property; scalar_tac
  have hb : bytes.val.length = 800 := length
  have hs : (i + 1#usize : Result Usize) = .ok (Usize.wrapping_add i 1#usize) := by
    change UScalar.add i 1#usize = _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    have hh := (Usize.wrapping_add i 1#usize).hBounds
    rw [hn] at hh
    change i.val + 1 < 2 ^ System.Platform.numBits at hh
    simp [hh,Result.ofOption]
    congr 1
    simpa only [Usize.wrapping_add_val_eq,UScalar.bv_toNat,UScalar.size_def] using hn.symm
  have hsize : 800 < Usize.size := by simpa using (800#usize).hSize
  have hm' : (32*i.val) % Usize.size = 32*i.val := Nat.mod_eq_of_lt (by omega)
  have ha' : (160+32*i.val) % Usize.size = 160+32*i.val := Nat.mod_eq_of_lt (by omega)
  have he' : (160+32*i.val+32) % Usize.size = 192+32*i.val := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hend : 192+32*i.val ≤ 800 := by omega
  have hdiff : 192+32*i.val-(160+32*i.val) = 32 := by omega
  have hrem : 32 ≤ 800-(160+32*i.val) := by omega
  have hd : (digestEncoderBytes (a.val[i.val]'(by omega))).val.length = 32 := by
    have := (digestEncoderBytes (a.val[i.val]'(by omega))).property
    scalar_tac
  simp [aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop.body,frontierIter,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,core.iter.traits.iterator.IteratorSliceIter,
    hs,hm,ha,he,hn,hl,hb,hi,hend,hrem,hm',ha',he',hdiff,digest_encoder_returns,
    Aeneas.Std.lift,Array.to_slice,Slice.len,Slice.length,
    core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice,Array.from_slice,List.slice,snapshotPut4,Slice.eq_iff,
    Nat.min_eq_left hend,Nat.min_eq_left hrem,hd]
  <;> rfl


#print axioms snapshot_write_step4
end AspisRefine.PoolHash4
end
