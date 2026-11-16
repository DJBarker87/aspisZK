import AspisCodecEncodeStep
import AspisCodecWide

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

theorem codec_usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    Usize.wrapping_add a b = c := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_add_val_eq,h,Nat.mod_eq_of_lt c.hSize]

def codecEncoderBytes (x : aspis_core.field.wide_exact.WideExact) : Array U8 32#usize :=
  let bytes := Array.repeat 32#usize 0#u8
  let bytes := codecPutWord bytes 0 x.c0.c0.a
  let bytes := codecPutWord bytes 1 x.c0.c0.b
  let bytes := codecPutWord bytes 2 x.c0.c1.a
  let bytes := codecPutWord bytes 3 x.c0.c1.b
  let bytes := codecPutWord bytes 4 x.c1.c0.a
  let bytes := codecPutWord bytes 5 x.c1.c0.b
  let bytes := codecPutWord bytes 6 x.c1.c1.a
  let bytes := codecPutWord bytes 7 x.c1.c1.b
  bytes

/-- The complete eight-step emitted writer, through the generic exact-update lemma. -/
theorem wide_encoder_returns (x : aspis_core.field.wide_exact.WideExact) :
    aspis_core.field.wide_exact.WideExact.to_le_bytes x = Result.ok (codecEncoderBytes x) := by
  unfold aspis_core.field.wide_exact.WideExact.to_le_bytes
  rw [aspis_core.field.wide_exact.WideExact.to_limbs]
  simp only [bind_ok]
  unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop
  rw [loop.eq_1]
  dsimp only
  rw [wide_encoder_step _ _ 0#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [codec_usize_add_eq 0#usize 1#usize 1#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [wide_encoder_step _ _ 1#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [codec_usize_add_eq 1#usize 1#usize 2#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [wide_encoder_step _ _ 2#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [codec_usize_add_eq 2#usize 1#usize 3#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [wide_encoder_step _ _ 3#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [codec_usize_add_eq 3#usize 1#usize 4#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [wide_encoder_step _ _ 4#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [codec_usize_add_eq 4#usize 1#usize 5#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [wide_encoder_step _ _ 5#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [codec_usize_add_eq 5#usize 1#usize 6#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [wide_encoder_step _ _ 6#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [codec_usize_add_eq 6#usize 1#usize 7#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [wide_encoder_step _ _ 7#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [codec_usize_add_eq 7#usize 1#usize 8#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  simp [aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body,
    aspis_core.field.wide_exact.WideExact.LIMB_COUNT,codecEncoderBytes,
    Aeneas.Std.Array.make,codecPutWord]

#print axioms codec_usize_add_eq
#print axioms wide_encoder_returns

theorem codec_u32_bytes_length (w : U32) : (core.num.U32.to_le_bytes w).val.length = 4 := by
  have := (core.num.U32.to_le_bytes w).property
  scalar_tac

theorem codec_u32_take (w : U32) (n : Nat) (h : 4 ≤ n) :
    (core.num.U32.to_le_bytes w).val.take n = (core.num.U32.to_le_bytes w).val := by
  exact List.take_of_length_le (by simpa only [codec_u32_bytes_length] using h)

/-- Literal bytes in the pinned limb order, before any field abstraction. -/
theorem codecEncoderBytes_val (x : aspis_core.field.wide_exact.WideExact) :
    (codecEncoderBytes x).val =
      (core.num.U32.to_le_bytes x.c0.c0.a).val ++
      (core.num.U32.to_le_bytes x.c0.c0.b).val ++
      (core.num.U32.to_le_bytes x.c0.c1.a).val ++
      (core.num.U32.to_le_bytes x.c0.c1.b).val ++
      (core.num.U32.to_le_bytes x.c1.c0.a).val ++
      (core.num.U32.to_le_bytes x.c1.c0.b).val ++
      (core.num.U32.to_le_bytes x.c1.c1.a).val ++
      (core.num.U32.to_le_bytes x.c1.c1.b).val := by
  simp [codecEncoderBytes,codecPutWord,Array.repeat,List.setSlice!,
    List.take_append,List.drop_append,List.append_assoc]
  simp [List.take_take,codec_u32_take]

#print axioms codec_u32_bytes_length
#print axioms codec_u32_take
#print axioms codecEncoderBytes_val
end AspisRefine
