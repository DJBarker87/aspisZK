import AspisCodecQM31

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

def codecWideWords (w0 w1 w2 w3 w4 w5 w6 w7 : U32) : aspis_core.field.wide_exact.WideExact :=
  { c0 := { c0 := { a := w0,b := w1 },c1 := { a := w2,b := w3 } },
    c1 := { c0 := { a := w4,b := w5 },c1 := { a := w6,b := w7 } } }

theorem wide_from_limbs_words (w0 w1 w2 w3 w4 w5 w6 w7 : U32) :
    aspis_core.field.wide_exact.WideExact.from_limbs (Array.make 8#usize [w0,w1,w2,w3,w4,w5,w6,w7]) =
      if w0 ≥ aspis_core.field.P then Result.ok none else
      if w1 ≥ aspis_core.field.P then Result.ok none else
      if w2 ≥ aspis_core.field.P then Result.ok none else
      if w3 ≥ aspis_core.field.P then Result.ok none else
      if w4 ≥ aspis_core.field.P then Result.ok none else
      if w5 ≥ aspis_core.field.P then Result.ok none else
      if w6 ≥ aspis_core.field.P then Result.ok none else
      if w7 ≥ aspis_core.field.P then Result.ok none else
      Result.ok (some (codecWideWords w0 w1 w2 w3 w4 w5 w6 w7)) := by
  simp [aspis_core.field.wide_exact.WideExact.from_limbs,Aeneas.Std.Array.index_usize,codecWideWords]

def codecSlice32 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : U8) : Slice U8 :=
  Slice.from [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] (by scalar_tac)

theorem wide_from_le_bytes_words (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : U8) :
    aspis_core.field.wide_exact.WideExact.from_le_bytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31) =
      aspis_core.field.wide_exact.WideExact.from_limbs (Array.make 8#usize [
        core.num.U32.from_le_bytes (Array.make 4#usize [b0,b1,b2,b3]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b4,b5,b6,b7]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b8,b9,b10,b11]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b12,b13,b14,b15]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b16,b17,b18,b19]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b20,b21,b22,b23]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b24,b25,b26,b27]),
        core.num.U32.from_le_bytes (Array.make 4#usize [b28,b29,b30,b31])]) := by
  simp [aspis_core.field.wide_exact.WideExact.from_le_bytes,
    aspis_core.field.wide_exact.WideExact.BYTE_LEN,codecSlice32,Slice.index_usize,Aeneas.Std.lift]

#print axioms wide_from_limbs_words
#print axioms wide_from_le_bytes_words
end AspisRefine
