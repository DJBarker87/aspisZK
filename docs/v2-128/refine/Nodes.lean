import Hash

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify

abbrev Buffer := Array PrefixedNode 21#usize
abbrev Keys := Array U32 21#usize
abbrev put {α : Type} (a : Array α 21#usize) (k : Usize) (x : α) :=
  Aeneas.Std.Array.set a k x
def get21 {α : Type} [Inhabited α] (a : Array α 21#usize) (i : Usize) :=
  a.val[i.val]?.getD default

theorem get_ok {α : Type} [Inhabited α] (a : Array α 21#usize) (i : Usize) (h : i.val < 21) :
    Array.index_usize a i = Result.ok (get21 a i) := by
  have he : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.index_usize,get21,List.getElem?_eq_getElem he]

theorem put_ok {α : Type} (a : Array α 21#usize) (i : Usize) (x : α) (h : i.val < 21) :
    Array.update a i x = Result.ok (put a i x) := by
  have he : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.update,put,Aeneas.Std.Array.set,List.getElem?_eq_getElem he]

theorem get_mut (a : Buffer) (w : Usize) (h : w.val < 21) :
    Array.index_mut_usize a w = Result.ok (get21 a w,put a w) := by
  simp [Array.index_mut_usize,get_ok _ _ h,put]

def replaceD (x : PrefixedNode) (d : Block) : PrefixedNode :=
  Array.from (x.val.take 8 ++ d.val) (by simp)

theorem digest_slot (x : PrefixedNode) :
    ∃ a, PrefixedNode.digest_mut x = Result.ok (a,replaceD x) := by
  obtain ⟨a,back,h,e⟩ := digest_back x
  have eq : back = replaceD x := by
    funext d
    apply Aeneas.Std.Array.ext
    rw [replaceD,Array.from_val,e]
  exact ⟨a,eq ▸ h⟩

def tag (x : PrefixedNode) := bytes ((x.val.take 8).drop 6) = [82,2]

theorem new_node :
    ∃ x, PrefixedNode.new_parent_prefixed = Result.ok x ∧ tag x := by
  simp [PrefixedNode.new_parent_prefixed,Array.update,tag,bytes,byte]

theorem write_prefixed (x : PrefixedNode) (d : Block) (h : tag x) :
    Prefixed (replaceD x d) (value d) := by
  rw [Prefixed,replaceD,Array.from_val,octets_value,List.drop_append_of_le_length (by simp)]
  unfold tag bytes at *
  rw [List.map_append,h]

theorem read_left (x : PrefixedNode) (d : Digest) (h : Prefixed x d) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) x { start := 6#usize, «end» := 40#usize }
      = Result.ok s ∧ bytes s.val = [82,2] ++ octets d := by
  simp [core.array.Array.index,core.ops.index.IndexSlice,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Array.to_slice,Slice.length,List.slice,List.take_of_length_le]
  exact h

theorem read_right (x : PrefixedNode) (d : Digest) (h : Prefixed x d) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) x { start := 8#usize, «end» := 40#usize }
      = Result.ok s ∧ bytes s.val = octets d := by
  have e := congrArg (List.drop 2) h
  simp [bytes] at e
  simp [core.array.Array.index,core.ops.index.IndexSlice,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Array.to_slice,Slice.length,List.slice,List.take_of_length_le]
  simpa [bytes] using e

#print axioms get_ok
#print axioms put_ok
#print axioms get_mut
#print axioms digest_slot
#print axioms new_node
#print axioms write_prefixed
#print axioms read_left
#print axioms read_right
end
end V2.Refine
