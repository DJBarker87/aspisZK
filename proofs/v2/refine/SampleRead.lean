import SampleMod
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

def raw (b : Block) (i : ℕ) := UScalar.cast .U64 (chunk b.to_slice i)

def rawWords (b : Block) : WideWords :=
  ⟨raw b 0,raw b 4,raw b 8,raw b 12,raw b 16,raw b 20,raw b 24,raw b 28⟩

theorem raw_small (b : Block) : SmallWords (rawWords b) := by
  have bound (i : ℕ) : (raw b i).val < 2^32 := by
    rw [raw,U32.cast_U64_val_eq]
    exact UScalar.hBounds _
  exact ⟨bound 0,bound 4,bound 8,bound 12,bound 16,bound 20,bound 24,bound 28⟩

theorem raw_number (b : Block) : number (rawWords b) = (value b).val := by
  have zero (x : Bytes) (i : ℕ) : weighted x i 0 = 0 := by simp [weighted]
  rw [digest_number,weighted_word _ _ 28,
    weighted_word _ _ 24,
    weighted_word _ _ 20,
    weighted_word _ _ 16,
    weighted_word _ _ 12,
    weighted_word _ _ 8,
    weighted_word _ _ 4,
    weighted_word _ _ 0,zero]
  simp only [number,rawWords,raw,U32.cast_U64_val_eq,chunk_val,Array.val_to_slice,Nat.reduceAdd,
    mul_zero,add_zero]

theorem raw_read (b : Block) (i j : Usize) (e : i.val+4 = j.val) (bound : j.val ≤ 32) :
    ∃ s y, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) b { start := i, «end» := j } = Result.ok s ∧
      core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s =
        Result.ok (.Ok y) ∧ UScalar.cast .U64 (core.num.U32.from_le_bytes y) = raw b i.val := by
  have read : ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) b { start := i, «end» := j } = Result.ok s ∧
      s.val = (b.val.drop i.val).take 4 := by
    simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index,Array.to_slice,Slice.length,List.slice,
      bound,show i.val ≤ j.val by omega,show j.val-i.val = 4 by omega]
  obtain ⟨s,hs,es⟩ := read
  have len : s.val.length = 4 := by
    rw [es,List.length_take,List.length_drop,b.property,UScalar.ofNatCore_val_eq,Nat.min_eq_left (by omega)]
  let y : Array U8 4#usize := Array.from s.val len
  refine ⟨s,y,hs,?_,?_⟩
  · simp [core.array.TryFromArrayCopySlice.try_from,Slice.length,len,y]
  have eq : y = Array.make 4#usize [atByte b.to_slice i.val,atByte b.to_slice (i.val+1),
      atByte b.to_slice (i.val+2),atByte b.to_slice (i.val+3)] := by
    apply Aeneas.Std.Array.ext
    simp only [y,Array.from_val,es,Array.make_val]
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop,b.property,UScalar.ofNatCore_val_eq,List.length_cons,
        List.length_nil]
      omega
    intro k hk hl
    have lt : k < 4 := by simpa using hl
    have valid : i.val+k < b.val.length := by rw [b.property,UScalar.ofNatCore_val_eq]; omega
    rw [List.getElem_take,List.getElem_drop]
    interval_cases k <;> simp [atByte,List.getElem?_eq_getElem valid]
    rw [List.getElem?_eq_getElem (by omega),Option.getD_some]
  rw [eq]
  rfl

#print axioms raw_small
#print axioms raw_number
#print axioms raw_read
end
end V2.Refine
