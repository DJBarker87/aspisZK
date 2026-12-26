import Parse14
import RegionBase14

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover12
open V2.Prover11 (Pinned11)
open aspis_core.field.quintic aspis_core.field.decic f5w24_verify alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
theorem inactive_zero : Decic.from_le_bytes inactive = Result.ok (some Decic.ZERO) := by
  have h : inactive = Array.to_slice (Array.repeat 40#usize 0#u8) := by
    apply unique_slice
    rw [inactive_bytes]
    rfl
  let z := Array.to_slice (Array.repeat 20#usize 0#u8)
  have left : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      inactive {«end» := 20#usize} = Result.ok z := by
    rw [h]
    simp [z,core.slice.index.SliceIndexRangeToUsizeSlice.index,Slice.length,
      List.take_replicate,Array.to_slice,Array.repeat_val]
    <;> rfl
  have right : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      inactive {start := 20#usize, «end» := 40#usize} = Result.ok z := by
    rw [h]
    simp [z,core.slice.index.SliceIndexRangeUsizeSlice.index,Slice.length,List.slice,
      List.take_replicate,List.drop_replicate,Array.to_slice,Array.repeat_val]
    <;> rfl
  have length : Slice.len inactive = 40#usize := by rw [h]; rfl
  have zero (i : ℕ) (hi : i < 17) : chunk z i = 0#u32 := by
    apply UScalar.val_eq_imp
    rw [chunk_val]
    have bz : bytes z.val = List.replicate 20 0 := by
      simp [z,bytes,Array.repeat_val,byte]
      <;> rfl
    rw [bz]
    exact (show ∀ j : Fin 17, Payload.word (List.replicate 20 0) j.val = 0 by decide +kernel) ⟨i,hi⟩
  have eq : Opening.unpack z = Quintic.ZERO := by
    apply Aeneas.Std.Array.ext
    rw [Opening.unpack,zero 0 (by decide),zero 4 (by decide),zero 8 (by decide),
      zero 12 (by decide),zero 16 (by decide),Quintic.ZERO,Array.repeat_val]
    rfl
  have f : Quintic.from_le_bytes z = Result.ok (some Quintic.ZERO) := by
    rw [f_parse z rfl,eq,
      if_pos quintic_zero_canon]
  unfold Decic.ZERO
  simp only [Decic.from_le_bytes,length,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    left,right,bind_ok,f,core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.ok_or_some,core.result.Result.Insts.CoreOpsTry.branch]
  <;> rfl

#print axioms inactive_zero
end
end V2.Prover14.Opening
