import AspisPaymentDigestImage

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open aspis_statement.pool_v1.pair_terminal

def frontierIter (a : Array (Array U32 8#usize) 20#usize) (i : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array U32 8#usize)) :=
  ⟨⟨Array.to_slice a, i.val⟩,i⟩

def frontierPut (bytes : Array U8 688#usize) (i : Nat) (a : Array U32 8#usize) :
    Array U8 688#usize :=
  Array.from (List.setSlice! bytes.val (48 + 32*i) (digestEncoderBytes a).val) (by simp)

/-- Every wrapping index of the twenty-node writer is exact under its guard. -/
theorem frontier_indices (i : Usize) (h : i.val < 20) :
    (Usize.wrapping_mul 32#usize i).val = 32*i.val ∧
    (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)).val = 48+32*i.val ∧
    (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val = 80+32*i.val ∧
    (Usize.wrapping_add i 1#usize).val = i.val+1 := by
  have hs : 688 < UScalar.size .Usize := by simpa only [Usize.size,UScalar.size,UScalar.ofNatCore_val_eq] using (688#usize).hSize
  have hm : (Usize.wrapping_mul 32#usize i).val = 32*i.val := by
    rw [Usize.wrapping_mul_val_eq]
    simp only [UScalar.ofNatCore_val_eq]
    change (32*i.val) % UScalar.size .Usize = 32*i.val
    exact Nat.mod_eq_of_lt (by omega)
  have ha : (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)).val = 48+32*i.val := by
    rw [Usize.wrapping_add_val_eq,hm]
    simp only [UScalar.ofNatCore_val_eq]
    change (48+32*i.val) % UScalar.size .Usize = 48+32*i.val
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hm,ha,?_,?_⟩
  · rw [Usize.wrapping_add_val_eq,ha]
    simp only [UScalar.ofNatCore_val_eq]
    change (48+32*i.val+32) % UScalar.size .Usize = 80+32*i.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Usize.wrapping_add_val_eq]
    simp only [UScalar.ofNatCore_val_eq]
    change (i.val+1) % UScalar.size .Usize = i.val+1
    exact Nat.mod_eq_of_lt (by omega)

/-- One bounded symbolic writer step; the digest encoder stays opaque. -/
theorem frontier_encode_step (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Usize) (hi : i.val < 20) :
    encode_pool_v1_pair_verified_afterstate_v1_loop.body (frontierIter a i) bytes =
      .ok (.cont (frontierIter a (Usize.wrapping_add i 1#usize),
        frontierPut bytes i.val (a.val[i.val]'(by have := a.property; scalar_tac)))) := by
  obtain ⟨hm,ha,he,hn⟩ := frontier_indices i hi
  have hl : a.val.length = 20 := by have := a.property; scalar_tac
  have hb : bytes.val.length = 688 := by have := bytes.property; scalar_tac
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
  simp [encode_pool_v1_pair_verified_afterstate_v1_loop.body,frontierIter,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,core.iter.traits.iterator.IteratorSliceIter,
    hs,hm,ha,he,hn,hl,hb,hi,hend,hrem,hm',ha',he',hdiff,digest_encoder_returns,
    Aeneas.Std.lift,Array.to_slice,Slice.len,Slice.length,
    core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice,Array.from_slice,List.slice,frontierPut,
    Nat.min_eq_left hend,Nat.min_eq_left hrem,hd]
  <;> rfl

#print axioms frontier_indices
#print axioms frontier_encode_step
end AspisRefine.Payment.Codecs
