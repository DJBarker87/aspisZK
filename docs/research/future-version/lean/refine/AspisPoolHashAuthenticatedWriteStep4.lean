import AspisPoolHashShape4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment.Codecs AspisRefine.Pool

def slicePut4 (bytes : Slice U8) (length : bytes.val.length = 688) (i : Nat) (node : Digest12) : Slice U8 :=
  Array.to_slice (Array.make 688#usize (List.setSlice! bytes.val (48+32*i) (digestEncoderBytes node).val) (by simp [length]))

theorem authenticated_write_step4 (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Slice U8) (length : bytes.val.length = 688) (i : Usize) (hi : i.val < 20) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop2.body (frontierIter a i) bytes =
      .ok (.cont (frontierIter a (Usize.wrapping_add i 1#usize),
        slicePut4 bytes length i.val (a.val[i.val]'(by have := a.property; scalar_tac)))) := by
  obtain ⟨hm,ha,he,hn⟩ := frontier_indices i hi
  have hl : a.val.length = 20 := by have := a.property; scalar_tac
  have hb : bytes.val.length = 688 := length
  have hs : (i + 1#usize : Result Usize) = .ok (Usize.wrapping_add i 1#usize) := by
    change UScalar.add i 1#usize = _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    have hh := (Usize.wrapping_add i 1#usize).hBounds
    rw [hn] at hh
    change i.val + 1 < 2 ^ System.Platform.numBits at hh
    simp [hh,Result.ofOption]
    congr 1
    simpa only [Usize.wrapping_add_val_eq,UScalar.bv_toNat,UScalar.size_def] using hn.symm
  have hsize : 688 < Usize.size := by simpa using (688#usize).hSize
  have hm' : (32*i.val) % Usize.size = 32*i.val := Nat.mod_eq_of_lt (by omega)
  have ha' : (48+32*i.val) % Usize.size = 48+32*i.val := Nat.mod_eq_of_lt (by omega)
  have he' : (48+32*i.val+32) % Usize.size = 80+32*i.val := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hend : 80+32*i.val ≤ 688 := by omega
  have hdiff : 80+32*i.val-(48+32*i.val) = 32 := by omega
  have hrem : 32 ≤ 688-(48+32*i.val) := by omega
  have hd : (digestEncoderBytes (a.val[i.val]'(by omega))).val.length = 32 := by
    have := (digestEncoderBytes (a.val[i.val]'(by omega))).property
    scalar_tac
  simp [pair_forest.encode_lane_from_authenticated_result_v1_loop2.body,frontierIter,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,core.iter.traits.iterator.IteratorSliceIter,
    hs,hm,ha,he,hn,hl,hb,hi,hend,hrem,hm',ha',he',hdiff,digest_encoder_returns,
    Aeneas.Std.lift,Array.to_slice,Slice.len,Slice.length,
    core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice,Array.from_slice,List.slice,slicePut4,Slice.eq_iff,
    Nat.min_eq_left hend,Nat.min_eq_left hrem,hd]
  <;> rfl


#print axioms authenticated_write_step4
end AspisRefine.PoolHash4
end
