import compose5.Return
import compose5.Range
import compose5.Trial
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2 AspisV2.r1_pool_adapter_w24
open AspisV2.aspis_statement.pool_v1.f5w24_types
open V2.Funds10.Sample alloc.vec

open V2.Refine.Iff.Fixture V2.Funds2.RuntimeRows24 V2.Funds10
open AspisV2.aspis_r1_cost_probe

theorem payment_input : payBytes.to_slice = fixtureSlices.pay_bytes := by
  apply (Slice.eq_iff _ _).mpr
  rfl

theorem live_input : data2.val.drop 80 = fixtureSlices.live_tree_bytes.val := by rfl

theorem after_input : candidate.to_slice = fixtureSlices.afterstate_bytes := by
  apply (Slice.eq_iff _ _).mpr
  rfl

theorem buffer_input : staged.to_slice.val = candidate.val ++ fixtureProof.val := by
  rw [Array.val_to_slice,staged,Array.from_val,candidate,Array.from_val]
  rfl

theorem range_first {n : Usize} {x y : Slice U8} {rest : List U8}
    (size : y.val.length = n.val) (data : x.val = y.val ++ rest) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      x { «end» := n } = .ok y := by
  have le : n.val ≤ x.length := by
    change n.val ≤ x.val.length
    rw [data,List.length_append,size]; omega
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index
  simp only [le, ↓reduceIte]
  apply congrArg Result.ok
  apply (Slice.eq_iff _ _).mpr
  rw [Slice.from_val,data,← size,List.slice,List.drop_zero,Nat.sub_zero,List.take_left]

theorem first848 :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      staged.to_slice { «end» := 848#usize } = .ok candidate.to_slice :=
  range_first (rest := fixtureProof.val) (by rw [Array.val_to_slice,Array.property])
    (by rw [Array.val_to_slice candidate]; exact buffer_input)

theorem live848 :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      data2.to_slice { start := LANE_HEADER_24_BYTES } = .ok fixtureSlices.live_tree_bytes := by
  unfold LANE_HEADER_24_BYTES
  have le : (80#usize).val ≤ data2.to_slice.length := by
    change 80 ≤ data2.to_slice.val.length
    rw [Array.val_to_slice,Array.property]; decide
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index
  simp only [le, ↓reduceIte]
  apply congrArg Result.ok
  apply (Slice.eq_iff _ _).mpr
  unfold Slice.drop
  rw [Slice.from_val,Array.val_to_slice]
  exact live_input

theorem suffix65372 :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      staged.to_slice { start := 848#usize, «end» := 66220#usize } = .ok fixtureProof := by
  exact range_tail (by decide) (by rw [Array.val_to_slice,Array.property])
    candidate.property buffer_input

theorem suffix316 :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      request.to_slice { start := 113#usize, «end» := 429#usize } = .ok payBytes.to_slice := by
  apply range_tail (p := request.val.take 113) (by decide)
  · rw [Array.val_to_slice,Array.property]
  · rw [List.length_take,Array.property]; rfl
  · rw [Array.val_to_slice,Array.val_to_slice,payBytes,Array.from_val,List.take_append_drop]

#print axioms first848
#print axioms live848
#print axioms suffix65372
#print axioms suffix316
end V2.Compose.Step3.Capture
