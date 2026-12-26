import ScanOffsets
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

abbrev openRange (i : Usize) : core.ops.range.Range Usize := ⟨i,21#usize⟩

theorem next_opening (i : Usize) (hi : i.val < 21) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (openRange i) =
      Result.ok (some i,openRange (inc i)) := by
  simp [core.iter.range.IteratorRange.next,openRange,core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.clone.CloneUsize,core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt,core.iter.range.UScalarStep.forward_checked,hi]
  have small : 21 ≤ UScalar.max .Usize := by scalar_tac
  rw [dite_eq_left (hi.trans_le small),bind_ok]
  dsimp only
  congr 3
  symm
  apply usize_wrapping_add_eq
  rfl

theorem opening_inc (i : Usize) (hi : i.val < 21) : (inc i).val = i.val+1 := by
  have lo := UScalar.hSize 21#usize
  change 21 < _ at lo
  rw [inc,Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]

def openPos (i : Usize) := Usize.wrapping_mul i 928#usize

theorem open_pos (i : Usize) (hi : i.val ≤ 21) : (openPos i).val = 928*i.val := by
  have lo := UScalar.hSize 19488#usize
  change 19488 < _ at lo
  rw [openPos,Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mul_comm,Nat.mod_eq_of_lt (by omega)]

theorem opening_slices (b : Slice U8) (len : b.val.length = 19488) (i : Usize) (hi : i.val < 21) :
    ∃ q u v, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      b { start := openPos i, «end» := openPos (inc i) } = Result.ok q ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      q { «end» := 672#usize } = Result.ok u ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      q { start := 736#usize, «end» := 896#usize } = Result.ok v ∧
    u.val.length = 672 ∧ v.val.length = 160 ∧
    bytes u.val = slice (bytes b.val) (928*i.val) 672 ∧
    bytes v.val = slice (bytes b.val) (928*i.val+736) 160 := by
  have nxt := opening_inc i hi
  have a := open_pos i hi.le
  have z := open_pos (inc i) (by omega)
  obtain ⟨q,get,l,h⟩ := region b (openPos i) (openPos (inc i)) 928 (by omega) (by omega)
  obtain ⟨v,ev,lv,hv⟩ := region q 736#usize 896#usize 160 (by simp) (by simp [l])
  have first : ∃ u, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      q { «end» := 672#usize } = Result.ok u ∧ u.val.length = 672 ∧
      bytes u.val = (bytes q.val).take 672 := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,Slice.length,l,List.slice,bytes]
  obtain ⟨u,eu,lu,hu⟩ := first
  refine ⟨q,u,v,get,eu,ev,lu,lv,?_,?_⟩
  · simp [hu,h,a,List.take_take,slice]
  · simp [hv,h,a,List.take_take,slice,List.drop_take]

#print axioms next_opening
#print axioms opening_inc
#print axioms open_pos
#print axioms opening_slices
end
end V2.Refine
