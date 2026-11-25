import I3LaneCell
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem array_slice_readback {α : Type} {n : Usize} (a : Array α n)
    (lo hi : Usize) (s : Slice α)
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice α)) a {start:=lo,«end»:=hi}=ok s) :
    s.val=a.val.slice lo.val hi.val := by
  simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · have he := Result.ok_injective h
    rw [←he]
    simp only [Array.to_slice,Slice.from_val]
  · simp at h

theorem slice_list_read {α : Type} [Inhabited α] (a : List α) (lo hi i : Nat)
    (hlo : lo≤hi) (hhi : hi≤a.length) (hiIndex : i<hi-lo) :
    (a.slice lo hi)[i]! =a[lo+i]! := by
  have ht : i<((a.drop lo).take (hi-lo)).length := by
    simp only [List.length_take,List.length_drop]
    omega
  have ha : lo+i<a.length := by omega
  simp only [List.slice,getElem!_pos ((a.drop lo).take (hi-lo)) i ht,List.getElem_take,List.getElem_drop,
    getElem!_pos a (lo+i) ha,Nat.add_comm]

theorem array_slice_total {α : Type} {n : Usize} (a : Array α n) (lo hi : Usize)
    (hlo : lo.val≤hi.val) (hhi : hi.val≤a.length) :
    ∃ s : Slice α, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice α)) a {start:=lo,«end»:=hi}=ok s ∧
      s.val=a.val.slice lo.val hi.val := by
  simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index]
  split
  · refine ⟨_,rfl,?_⟩
    simp only [Array.to_slice,Slice.from_val]
  · rename_i hbad
    exfalso
    apply hbad
    simpa [Array.to_slice,Slice.length,Array.length,Slice.from_val] using And.intro hlo hhi

#print axioms array_slice_total
#print axioms array_slice_readback
#print axioms slice_list_read
end I3
