import Hash

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify

abbrev State := TranscriptF5 SolanaDigest

theorem prefix_copy {n : Usize} (z : Array U8 n) (h : 32 ≤ n.val) (d : Block) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) z {«end» := 32#usize}
        = Result.ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a (Array.to_slice d) =
        Result.ok (Array.to_slice d) ∧
      (back (Array.to_slice d)).val = d.val ++ z.val.drop 32 := by
  simp [core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    Array.to_slice,Array.from_slice,core.slice.Slice.copy_from_slice,
    Slice.len,Slice.length,List.slice,h]
  simp [List.setSlice!,h,List.take_of_length_le]

theorem set_byte {n : Usize} (x : Array U8 n) (i : Usize) (b : U8)
    (h : i.val < n.val) :
    ∃ y, Array.update x i b = Result.ok y ∧ y.val = x.val.set i.val b := by
  have hi : i.val < x.val.length := by rw [x.property]; exact h
  simp [Array.update,List.getElem?_eq_getElem hi]

theorem suffix_copy (x : Array U8 38#usize) (w : U32) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) x {start := 34#usize,«end» := 38#usize}
        = Result.ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a (Array.to_slice (core.num.U32.to_le_bytes w)) =
        Result.ok (Array.to_slice (core.num.U32.to_le_bytes w)) ∧
      (back (Array.to_slice (core.num.U32.to_le_bytes w))).val =
        x.val.take 34 ++ (core.num.U32.to_le_bytes w).val := by
  simp [core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice,Array.from_slice,core.slice.Slice.copy_from_slice,
    Slice.len,Slice.length,List.slice]
  simp [List.setSlice!,List.take_of_length_le]

theorem row_byte (r : U8) :
    byte (U8.wrapping_add 160#u8 r) = (160+r.val).toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [byte_val,U8.wrapping_add_val_eq,nat8,UScalar.size_def]
  rfl

theorem header_bytes (d : Block) (r : U8) (w : U32) :
    let l := d.val ++ List.replicate 6 0#u8
    let z := (l.set 32 0#u8).set 33 (U8.wrapping_add 160#u8 r)
    bytes (z.take 34 ++ (core.num.U32.to_le_bytes w).val) =
      octets (value d) ++ ([0,(160+r.val).toUInt8] ++ le32 w.val) := by
  have hd : d.val.length = 32 := d.property
  dsimp only
  rw [List.set_append_right _ _ hd.le,List.set_append_right _ _ (by omega),
    List.take_append, List.take_of_length_le (show d.val.length ≤ 34 by omega),hd]
  have h : byte 0#u8 = 0 := rfl
  rw [octets_value,← word_bytes]
  simp [bytes,row_byte,h]

theorem advance_bytes (d : Block) (k b : U8) :
    bytes ((d.val ++ [k]).set 32 b) = octets (value d) ++ [byte b] := by
  have h : d.val.length = 32 := d.property
  rw [List.set_append_right _ _ h.le,h,octets_value]
  simp [bytes]

#print axioms prefix_copy
#print axioms set_byte
#print axioms suffix_copy
#print axioms row_byte
#print axioms header_bytes
#print axioms advance_bytes
end
end V2.Refine
