import AspisPoolDigestCodec
import Mathlib.Tactic.IntervalCases

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.atomic_statement

def digestAt (a : Array U32 8#usize) (i : Fin 8) : U32 :=
  a.val[i.val]'(by have := a.property; scalar_tac)

theorem digest_eight (a : Array U32 8#usize) :
    a = Array.make 8#usize [digestAt a 0, digestAt a 1, digestAt a 2, digestAt a 3,
      digestAt a 4, digestAt a 5, digestAt a 6, digestAt a 7] := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · have := a.property; scalar_tac
  · intro i hi hi'
    have hb : i < 8 := by have := a.property; scalar_tac
    interval_cases i <;> rfl

theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    Usize.wrapping_add a b = c := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_add_val_eq, h, Nat.mod_eq_of_lt c.hSize]

def digestEncoderBytes (a : Array U32 8#usize) : Array U8 32#usize :=
  let bytes := Array.repeat 32#usize 0#u8
  let bytes := digestPut bytes 0 (digestAt a 0)
  let bytes := digestPut bytes 1 (digestAt a 1)
  let bytes := digestPut bytes 2 (digestAt a 2)
  let bytes := digestPut bytes 3 (digestAt a 3)
  let bytes := digestPut bytes 4 (digestAt a 4)
  let bytes := digestPut bytes 5 (digestAt a 5)
  let bytes := digestPut bytes 6 (digestAt a 6)
  let bytes := digestPut bytes 7 (digestAt a 7)
  bytes

/-- Eight applications of the bounded step; no recursive simplifier unfolding. -/
theorem digest_encoder_returns (a : Array U32 8#usize) :
    encode_digest_canonical a = .ok (digestEncoderBytes a) := by
  unfold encode_digest_canonical
  simp only [Array.to_slice, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, Aeneas.Std.lift, bind_ok]
  change encode_digest_canonical_loop (digestIter a 0#usize) _ = _
  unfold encode_digest_canonical_loop
  rw [loop.eq_1]
  dsimp only
  rw [digest_encode_step _ _ 0#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [usize_add_eq 0#usize 1#usize 1#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [digest_encode_step _ _ 1#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [usize_add_eq 1#usize 1#usize 2#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [digest_encode_step _ _ 2#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [usize_add_eq 2#usize 1#usize 3#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [digest_encode_step _ _ 3#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [usize_add_eq 3#usize 1#usize 4#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [digest_encode_step _ _ 4#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [usize_add_eq 4#usize 1#usize 5#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [digest_encode_step _ _ 5#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [usize_add_eq 5#usize 1#usize 6#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [digest_encode_step _ _ 6#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [usize_add_eq 6#usize 1#usize 7#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [digest_encode_step _ _ 7#usize (by scalar_tac)]
  simp only [bind_ok]
  rw [usize_add_eq 7#usize 1#usize 8#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  have hl : a.val.length = 8 := by have := a.property; scalar_tac
  simp [encode_digest_canonical_loop.body, digestIter,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, Array.to_slice, Slice.len, Slice.length, hl,
    digestEncoderBytes, digestAt]

theorem word_bytes_length (w : U32) : (core.num.U32.to_le_bytes w).val.length = 4 := by
  have := (core.num.U32.to_le_bytes w).property
  scalar_tac

theorem word_take (w : U32) (n : Nat) (h : 4 ≤ n) :
    (core.num.U32.to_le_bytes w).val.take n = (core.num.U32.to_le_bytes w).val :=
  List.take_of_length_le (by simpa only [word_bytes_length] using h)

theorem digest_encoder_bytes (a : Array U32 8#usize) :
    digestEncoderBytes a = digestBytes8 (digestAt a 0) (digestAt a 1)
      (digestAt a 2) (digestAt a 3) (digestAt a 4) (digestAt a 5) (digestAt a 6) (digestAt a 7) := by
  apply Aeneas.Std.Array.ext
  simp [digestEncoderBytes, digestPut, Array.repeat, List.setSlice!,
    List.take_append, List.drop_append, List.append_assoc, digestBytes8]
  simp [List.take_take, word_take]

#print axioms digest_eight
#print axioms usize_add_eq
#print axioms digest_encoder_returns
#print axioms digest_encoder_bytes
end AspisRefine.Pool
