import compose5.Zero
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

open vault
theorem no_pubkey :
    parse_coption_pubkey (zeroData 36#usize) = .ok (.Ok none) := by
  unfold parse_coption_pubkey
  rw [ite_eq_right (by decide)]
  have x : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (zeroData 36#usize) {«end» := 4#usize} = .ok (zeroData 4#usize) := by rfl
  have y : token_array 4#usize (zeroData 4#usize) = .ok (.Ok (Array.repeat 4#usize 0#u8)) := by
    unfold token_array core.array.TryFromArrayCopySlice.try_from
    rw [dite_eq_left (by rfl),bind_ok]
    simp [core.result.Result.map_err]
    <;> rfl
  have z : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (zeroData 36#usize) {start := 4#usize} = .ok (zeroData 32#usize) := by rfl
  have u : core.num.U32.from_le_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by rfl
  simp only [x,y,z,u,bind_ok,lift,try_branch_ok,clear]
  rfl

#print axioms no_pubkey
theorem no_u64 :
    parse_coption_u64 (zeroData 12#usize) = .ok (.Ok none) := by
  unfold parse_coption_u64
  rw [ite_eq_right (by decide)]
  have x : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (zeroData 12#usize) {«end» := 4#usize} = .ok (zeroData 4#usize) := by rfl
  have y : token_array 4#usize (zeroData 4#usize) = .ok (.Ok (Array.repeat 4#usize 0#u8)) := by
    unfold token_array core.array.TryFromArrayCopySlice.try_from
    rw [dite_eq_left (by rfl),bind_ok]
    simp [core.result.Result.map_err]
    <;> rfl
  have z : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (zeroData 12#usize) {start := 4#usize} = .ok (zeroData 8#usize) := by rfl
  have u : core.num.U32.from_le_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by rfl
  simp only [x,y,z,u,bind_ok,lift,try_branch_ok,clear]
  rfl

#print axioms no_u64
end V2.Compose.Step3.Capture
