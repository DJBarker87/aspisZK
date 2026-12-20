import ChunkWords
import PaddingWord
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem scan_tail (b : Slice U8) (k : Usize) (hk : k.val ≠ 0) :
    ∃ j t, Slice.len b / k = Result.ok j ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        b {start := Usize.wrapping_mul j k} = Result.ok t ∧
      t.val = b.val.drop (k.val * (b.val.length/k.val)) := by
  obtain ⟨j,e,h,_⟩ := UScalar.div_bv_spec (Slice.len b) hk
  change j.val = b.val.length/k.val at h
  have le := Nat.mul_div_le b.val.length k.val
  have bound : b.val.length < UScalar.size .Usize := UScalar.hSize (Slice.len b)
  have eq : (Usize.wrapping_mul j k).val = k.val * (b.val.length/k.val) := by
    rw [Usize.wrapping_mul_val_eq,h,Nat.mul_comm,Nat.mod_eq_of_lt (le.trans_lt bound)]
  obtain ⟨t,ev,eq'⟩ := padding_tail b (Usize.wrapping_mul j k) (by rw [eq]; exact le)
  exact ⟨j,t,e,ev,eq' |>.trans (by rw [eq])⟩

theorem scan_parts (b t : Slice U8) (h : t.val = b.val.drop (32*(b.val.length/32))) :
    (firstWords (bytes b.val) (8*(b.val.length/32)) ∧
     firstWords (bytes t.val) (2*(t.val.length/8))) ↔
      firstWords (bytes b.val) (2*(b.val.length/8)) := by
  have len : t.val.length = b.val.length - 32*(b.val.length/32) := by rw [h,List.length_drop]
  have eq (i : ℕ) : Payload.word (bytes t.val) (4*i) =
      Payload.word (bytes b.val) (4*(8*(b.val.length/32)+i)) := by
    rw [show 4*(8*(b.val.length/32)+i) = 32*(b.val.length/32)+4*i by omega]
    simp [h,Payload.word,bytes,Nat.add_assoc]
  constructor
  · rintro ⟨a,c⟩ i hi
    by_cases lo : i < 8*(b.val.length/32)
    · exact a i lo
    have good := c (i-8*(b.val.length/32)) (by omega)
    rwa [eq,Nat.add_sub_of_le (by omega)] at good
  · intro all
    refine ⟨fun i hi => all i (by omega),fun i hi => ?_⟩
    rw [eq]
    exact all _ (by omega)

#print axioms scan_tail
#print axioms scan_parts
end
end V2.Refine
