import AspisMerkleCountedVerdict

/-! Exact bounded proof-slice access, including the emitted panic branch. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1

def rangeSlice (proof : Slice U8) (start stop : Nat) : Slice U8 :=
  Slice.from ((proof.val.drop start).take (stop-start)) (by
    have bound := proof.length_ineq
    simp only [List.length_take,List.length_drop]
    omega)

theorem range_slice_read (proof : Slice U8) (start stop : Usize) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      proof {start := start, «end» := stop} =
      if start.val ≤ stop.val ∧ stop.val ≤ proof.val.length then
        .ok (rangeSlice proof start.val stop.val) else .fail .panic := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    UScalar.le_equiv,Slice.length,rangeSlice,List.slice]

theorem rangeSlice_length (proof : Slice U8) (start stop : Nat)
    (ordered : start ≤ stop) (available : stop ≤ proof.val.length) :
    (rangeSlice proof start stop).val.length = stop-start := by
  simp only [rangeSlice,Slice.from_val,List.length_take,List.length_drop]
  omega

#print axioms range_slice_read
#print axioms rangeSlice_length
end AspisRefine.Merkle
