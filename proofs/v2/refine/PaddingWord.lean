import Frontier
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

-- Adapted from AspisMerklePaddingWord.lean at 1b85fbcc301.
abbrev WordBytes := Array U8 8#usize

theorem word64_zero (a : WordBytes) :
    core.num.U64.from_le_bytes a = 0#u64 ↔ a.val = List.replicate 8 0#u8 := by
  constructor
  · intro zero
    have hz : (BitVec.fromLEBytes (a.val.map U8.bv)).toNat = 0 := by
      simpa only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast, show (0#u64).bv.toNat = 0 by rfl] using congrArg UScalar.val zero
    have hzVec : BitVec.fromLEBytes (a.val.map U8.bv) = 0 := by
      apply BitVec.eq_of_toNat_eq
      simpa using hz
    apply List.ext_getElem
    · simp [a.property]
    · intro i hi hj
      have ib : i < 8 := by simpa using hi
      simp only [List.getElem_replicate]
      have byteZero : a.val[i].bv = (0#u8).bv := by
        apply BitVec.eq_of_getLsbD_eq_iff.mpr
        intro j jb
        have div : (8*i+j)/8 = i := by omega
        have mod : (8*i+j)%8 = j := by omega
        have bit := congrArg (fun v => v[8*i+j]!) hzVec
        simpa [BitVec.fromLEBytes_getElem!, div, mod, getElem!_pos,
          List.length_map, hi, List.getElem?_eq_getElem hi, _root_.Byte.testBit, BitVec.getLsbD] using bit
      apply UScalar.eq_of_val_eq
      simpa using congrArg BitVec.toNat byteZero
  · intro zero
    have arrayZero : a = Array.repeat 8#usize 0#u8 := by
      apply (Array.eq_iff _ _).mpr
      simpa [Array.repeat] using zero
    rw [arrayZero]
    decide


theorem padding_tail (nodes : Slice U8) (k : Usize) (hk : k.val ≤ nodes.val.length) :
    ∃ rem, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      nodes { start := k } = Result.ok rem ∧ rem.val = nodes.val.drop k.val := by
  simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index,Slice.length,hk]

def zeroPad (xs : List U8) := xs = List.replicate xs.length 0#u8

theorem zero_split (xs : List U8) (h : 8 ≤ xs.length) :
    zeroPad xs ↔ zeroPad (xs.take 8) ∧ zeroPad (xs.drop 8) := by
  unfold zeroPad
  rw [List.length_take,Nat.min_eq_left h,List.length_drop]
  constructor
  · intro e
    exact ⟨by rw [e,List.take_replicate,Nat.min_eq_left h],
      by rw [e,List.drop_replicate,List.length_replicate]⟩
  · rintro ⟨a,b⟩
    calc
      xs = xs.take 8 ++ xs.drop 8 := (List.take_append_drop _ _).symm
      _ = _ := by rw [a,b,← List.replicate_add,Nat.add_sub_of_le h]

theorem or_zero (x y : U64) : (x ||| y) = 0#u64 ↔ x = 0#u64 ∧ y = 0#u64 := by
  have eq (u : U64) : u = 0#u64 ↔ u.val = 0 :=
    ⟨fun h => congrArg UScalar.val h,fun h => UScalar.val_eq_imp _ _ h⟩
  rw [eq,eq x,eq y,UScalar.val_or]
  constructor
  · intro e
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      have h := congrArg (fun n => Nat.testBit n i) e <;> simp at h ⊢
    · exact h.1
    · exact h.2
  · rintro ⟨a,b⟩
    simp [a,b]

#print axioms word64_zero
#print axioms padding_tail
#print axioms zero_split
#print axioms or_zero
end
end V2.Refine
