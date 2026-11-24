import AspisPoolPaymentInverse

/-! Symbolic byte write and read at an arbitrary list offset. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix63
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

theorem word_slice63 (before after : List U8) (word : U64) :
    (before ++ (core.num.U64.to_le_bytes word).val ++ after).slice
      before.length (before.length + 8) = (core.num.U64.to_le_bytes word).val := by
  simp [List.slice, List.drop_append, List.take_append]

theorem word_write_slice63 (bytes : List U8) (offset : Nat) (word : U64)
    (bound : offset + 8 ≤ bytes.length) :
    (List.setSlice! bytes offset (core.num.U64.to_le_bytes word).val).slice offset (offset + 8) =
      (core.num.U64.to_le_bytes word).val := by
  have hmin : min 8 (bytes.length - offset) = 8 := Nat.min_eq_left (by omega)
  simp [List.setSlice!, List.slice, List.drop_append, List.take_append,
    List.take_take, hmin, Nat.min_eq_left (by omega : offset ≤ bytes.length)]

theorem word_write_read63 (bytes : List U8) (offset : Nat) (word : U64)
    (bound : offset + 8 ≤ bytes.length)
    (hsize : ((List.setSlice! bytes offset (core.num.U64.to_le_bytes word).val).slice
      offset (offset + 8)).length = (8#usize).val) :
    core.num.U64.from_le_bytes (Array.make 8#usize
      ((List.setSlice! bytes offset (core.num.U64.to_le_bytes word).val).slice
        offset (offset + 8)) hsize) = word := by
  have h : Array.make 8#usize
      ((List.setSlice! bytes offset (core.num.U64.to_le_bytes word).val).slice
        offset (offset + 8)) hsize = core.num.U64.to_le_bytes word := by
    apply Aeneas.Std.Array.ext
    simpa only [Array.make_val] using word_write_slice63 bytes offset word bound
  rw [h, u64_bytes_roundtrip]

#print axioms word_write_read63
#print axioms word_slice63
#print axioms word_write_slice63
end AspisRefine.BorrowFix63
end
