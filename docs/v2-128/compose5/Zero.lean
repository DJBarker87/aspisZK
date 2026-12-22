import compose4.Custody
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

open vault
theorem zeros (bytes : Slice U8) (allZero : ∀ b ∈ bytes.val, b = 0#u8)
    (i : Usize) : require_zero_loop bytes false i = .ok false := by
  unfold require_zero_loop
  rw [loop]
  by_cases h : i < bytes.len
  · have hi : i.val < bytes.val.length := h
    have idx : bytes.index_usize i = .ok bytes.val[i.val] := by
      simp [Slice.index_usize, hi]
    have z := allZero _ (List.getElem_mem hi)
    have body : require_zero_loop.body bytes false i = .ok (.cont (false,i.wrapping_add 1#usize)) := by
      simp [require_zero_loop.body,h,idx,z,lift]
    simp only [body,bind_ok]
    exact zeros bytes allZero (i.wrapping_add 1#usize)
  · simp [require_zero_loop.body,h]
termination_by bytes.val.length - i.val
decreasing_by
  have bound : i.val + 1 < UScalar.size .Usize := by
    have hl : bytes.val.length < UScalar.size .Usize := UScalar.hSize bytes.len
    omega
  rw [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt bound]
  omega

def zeroData (n : Usize) := (Array.repeat n 0#u8).to_slice
theorem clear (n : Usize) : require_zero (zeroData n) = .ok (.Ok ()) := by
  have z : ∀ b ∈ (zeroData n).val, b = 0#u8 := by
    simp [zeroData, Array.repeat]
  unfold require_zero
  simp only [zeros _ z, bind_ok, Bool.false_eq_true, ↓reduceIte]

#print axioms clear
end V2.Compose.Step3.Capture
