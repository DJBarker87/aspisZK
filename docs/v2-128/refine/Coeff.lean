import Horner
import LeafBytes
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

def WellFormed (x : Bytes) := validPair (x.take 40) ∧ validPair (x.drop 40)

theorem pair_at (b : Slice U8) (laws : OptionLaws) :
    (¬ validPair (bytes b.val) ∧ Decic.from_le_bytes b = Result.ok none) ∨
    ∃ a, validPair (bytes b.val) ∧ Decic.from_le_bytes b = Result.ok (some a) ∧
      CanonG a ∧ absG a = readG (bytes b.val) 0 := by
  classical
  obtain ⟨u,r,m,c⟩ := g_decode laws b
  split at m
  · rename_i h
    cases u with
    | none => contradiction
    | some a => exact Or.inr ⟨a,h,r,c _ rfl,Option.some.inj m⟩
  · rename_i h
    exact Or.inl ⟨h,r.trans (by simpa using congrArg (@Result.ok (Option G)) m)⟩

theorem coefficients (b : Slice U8) (len : b.val.length = 80) :
    ∃ l r : Slice U8,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      b { «end» := 40#usize } = Result.ok l ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      b { start := 40#usize, «end» := 80#usize } = Result.ok r ∧
    bytes l.val = (bytes b.val).take 40 ∧ bytes r.val = (bytes b.val).drop 40 ∧
    readG (bytes l.val) 0 = readG (bytes b.val) 0 ∧ readG (bytes r.val) 0 = readG (bytes b.val) 1 := by
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,Slice.length,len,List.slice,
    List.take_of_length_le,bytes]
  constructor
  · unfold readG
    congr 1
    funext j k
    simp only [Payload.word,List.getElem?_take]
    simp [show 20*j.val+4*k.val < 40 by omega,show 20*j.val+4*k.val+1 < 40 by omega,
      show 20*j.val+4*k.val+2 < 40 by omega,show 20*j.val+4*k.val+3 < 40 by omega]
  · simp [readG,Payload.word,List.getElem?_drop,Nat.add_assoc]

abbrev finalRange (i : Usize) : core.ops.range.Range Usize := ⟨i,6#usize⟩

theorem next_round (i : Usize) (hi : i.val < 6) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (finalRange i) =
      Result.ok (some i,finalRange (inc i)) := by
  simp [core.iter.range.IteratorRange.next,finalRange,core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.clone.CloneUsize,core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt,core.iter.range.UScalarStep.forward_checked,hi]
  have small : 6 ≤ UScalar.max .Usize := by
    scalar_tac
  rw [dite_eq_left (hi.trans_le small),bind_ok]
  dsimp only
  congr 3
  symm
  apply usize_wrapping_add_eq
  rfl

#print axioms pair_at
#print axioms coefficients
#print axioms next_round
end
end V2.Refine
