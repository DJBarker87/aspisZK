import AspisCodecIndex
import AspisCodecWideWords

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

def codecPutWord (bytes : Array U8 32#usize) (index : Nat) (word : U32) : Array U8 32#usize :=
  Array.from (List.setSlice! bytes.val (4 * index) (core.num.U32.to_le_bytes word).val)
    (by simp)

/-- One encoder iteration, including its no-wrap index bounds and exact byte update. -/
theorem wide_encoder_step (limbs : Array U32 8#usize) (bytes : Array U8 32#usize)
    (index : Usize) (h : index.val < 8) :
    aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body limbs bytes index =
      Result.ok (.cont (codecPutWord bytes index.val
        (limbs.val[index.val]'(by have := limbs.property; scalar_tac)),
        Usize.wrapping_add index 1#usize)) := by
  obtain ⟨hm,ha,hi⟩ := wide_encoder_index_no_wrap index h
  have hb : bytes.val.length = 32 := by have := bytes.property; scalar_tac
  have hl : limbs.val.length = 8 := by have := limbs.property; scalar_tac
  have hh : index < aspis_core.field.wide_exact.WideExact.LIMB_COUNT := by
    simpa [aspis_core.field.wide_exact.WideExact.LIMB_COUNT, UScalar.lt_equiv] using h
  have ha2 : (4 * index.val + 4) % Usize.size = 4 * index.val + 4 := by
    simpa only [Usize.wrapping_add_val_eq,hm,UScalar.ofNatCore_val_eq,UScalar.size_UScalarTyUsize] using ha
  have hsub : 4 * index.val + 4 - 4 * index.val = 4 := by omega
  have hrem : 4 ≤ 32 - 4 * index.val := by omega
  have hend : 4 * index.val + 4 ≤ 32 := by omega
  simp [aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body,hh,
    core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice,Array.from_slice,core.slice.Slice.copy_from_slice,
    Array.index_usize,Aeneas.Std.lift,hm,ha2,hb,hl,h,hend,codecPutWord,Slice.len,Slice.length,List.slice,
    Nat.min_eq_left hend,hsub,Nat.min_eq_left hrem]
  <;> rfl

#print axioms wide_encoder_step
end AspisRefine
