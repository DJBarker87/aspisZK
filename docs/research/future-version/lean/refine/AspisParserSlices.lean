import AspisParserCodecJoins
namespace AspisRefine.Parser
open Aeneas Aeneas.Std
open AspisR1.OraclePortCompactDraft

/-- A retained source slice; clipping is explicit in its list value. -/
def byteSlice (b : Slice U8) (off count : Nat) : Slice U8 :=
  Slice.from ((b.val.drop off).take count) (by
    have := b.property
    simp only [List.length_take, List.length_drop]
    omega)

@[simp] theorem modelBytes_byteSlice (b : Slice U8) (off count : Nat) :
    modelBytes (byteSlice b off count) = slice (modelBytes b) off count := by
  simp [byteSlice, modelBytes, slice, List.map_drop, List.map_take]

theorem byteSlice_length (b : Slice U8) (off count : Nat) (h : off+count ≤ b.val.length) :
    (byteSlice b off count).val.length = count := by
  simp [byteSlice, List.length_take, List.length_drop]
  omega

theorem range_index (b : Slice U8) (a z : Usize)
    (ha : a.val ≤ z.val) (hz : z.val ≤ b.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      b { start := a, «end» := z } = .ok (byteSlice b a.val (z.val-a.val)) := by
  simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    UScalar.le_equiv, ha, hz]
  apply Slice.ext
  simp [byteSlice, List.slice]

/-- The no-wrap bound here is weaker than the minimum supported word width. -/
theorem usize_wrapping_mul_val_small (x y : Usize) (h : x.val*y.val ≤ 65535) :
    (Usize.wrapping_mul x y).val = x.val*y.val := by
  rw [Usize.wrapping_mul_val_eq]
  apply Nat.mod_eq_of_lt
  have hh : 65535 < UScalar.size UScalarTy.Usize := UScalar.hSize 65535#usize
  omega

theorem usize_wrapping_add_val_small (x y : Usize) (h : x.val+y.val ≤ 65535) :
    (Usize.wrapping_add x y).val = x.val+y.val := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have hh : 65535 < UScalar.size UScalarTy.Usize := UScalar.hSize 65535#usize
  omega

#print axioms modelBytes_byteSlice
#print axioms byteSlice_length
#print axioms range_index
#print axioms usize_wrapping_mul_val_small
#print axioms usize_wrapping_add_val_small
end AspisRefine.Parser
