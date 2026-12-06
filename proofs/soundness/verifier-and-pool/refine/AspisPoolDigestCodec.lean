import AspisPoolSourceSteps

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.atomic_statement

theorem u32_bytes_roundtrip (x : U32) :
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

def digestBytes8 (a b c d e f g h : U32) : Array U8 32#usize :=
  Array.from (([a,b,c,d,e,f,g,h].map (fun x => (core.num.U32.to_le_bytes x).val)).flatten)
    (by simp [core.num.U32.to_le_bytes])


def digestIter (a : Array U32 8#usize) (i : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32) :=
  ⟨⟨Array.to_slice a, i.val⟩, i⟩

def digestPut (bytes : Array U8 32#usize) (i : Nat) (x : U32) : Array U8 32#usize :=
  Array.from (List.setSlice! bytes.val (4 * i) (core.num.U32.to_le_bytes x).val) (by simp)

/-- Every wrapping index in the digest loop is exact under its eight-word guard. -/
theorem digest_indices (i : Usize) (h : i.val < 8) :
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

/-- One symbolic step; checked enumeration increment and wrapping byte indices
are bounded independently of the platform word width. -/
theorem digest_encode_step (a : Array U32 8#usize) (bytes : Array U8 32#usize)
    (i : Usize) (hi : i.val < 8) :
    encode_digest_canonical_loop.body (digestIter a i) bytes =
      .ok (.cont (digestIter a (Usize.wrapping_add i 1#usize),
        digestPut bytes i.val (a.val[i.val]'(by have := a.property; scalar_tac)))) := by
  obtain ⟨hm, ha, hn⟩ := digest_indices i hi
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
    rw [Nat.mod_eq_of_lt (by omega : i.val * 4 < Usize.size)]
    omega
  have ha' : (i.val * 4 + 4) % Usize.size = 4 * i.val + 4 := by
    rw [Nat.mod_eq_of_lt (by omega : i.val * 4 + 4 < Usize.size)]
    omega
  have hrem : 4 ≤ 32 - 4 * i.val := by omega
  have hend : 4 * i.val + 4 ≤ 32 := by omega
  simp [encode_digest_canonical_loop.body, digestIter,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, core.iter.traits.iterator.IteratorSliceIter,
    hs, hn, hm, ha, hm', ha', hl, hb, hi, hend, hrem,
    bind_ok, Aeneas.Std.lift, Array.to_slice, Slice.len, Slice.length,
    aspis_core.field.M31.to_le_bytes,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice, Array.from_slice,
    List.slice, digestPut, Nat.min_eq_left hend, Nat.min_eq_left hrem]
  <;> rfl

#print axioms u32_bytes_roundtrip
#print axioms digest_indices
#print axioms digest_encode_step
end AspisRefine.Pool
