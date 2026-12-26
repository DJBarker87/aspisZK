import Root
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def compareRoot (lawful : Slice U8) (r : Block) :=
  core.cmp.impls.PartialEqShared.ne
    (Slice.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8) lawful r

theorem copied_read (law : RootLaw) (pn : PrefixedNode) (a : Digest) (r : Block)
    (h : bytes (pn.val.drop 8) = octets a) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) pn { start := 8#usize, «end» := 40#usize }
      = Result.ok s ∧ compareRoot s r = Result.ok (decide (a ≠ value r)) := by
  have e : ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) pn { start := 8#usize, «end» := 40#usize }
      = Result.ok s ∧ bytes s.val = octets a := by
    simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index,Array.to_slice,Slice.length,List.slice,
      List.take_of_length_le,h]
  obtain ⟨s,f,g⟩ := e
  exact ⟨s,f,by rw [compareRoot,law,g,← octets_value]; simp [octets_injective.eq_iff]⟩

def Prepared (d : Bool) (ix : Keys) (src : Bank) (n : Usize) (nodes : Slots) (xs : List Cell) :=
  Span d ix src n 0#usize xs ∧ Sorted xs ∧ Bounded xs ∧ Tagged d src ∧
  0 < n.val ∧ n.val ≤ 21 ∧ Safe nodes ∧ 32 ∣ nodes.1.val.length

open scoped Classical in
def verdict (d : Bool) (r q : Block) (nodes : Slots) (x : Cell) (l : ℕ) : Verdict :=
  if x.a ≠ value r then .Err .Merkle
  else if d ∧ x.b ≠ value q then .Err .Merkle
  else paddingVerdict (zeroPad (nodes.1.val.drop l) ∧ (d → zeroPad (nodes.2.val.drop l)))

def Report (H : Bytes → Block) (d : Bool) (nodes : Slots) (xs : List Cell)
    (r q : Block) (ks : List Bytes) (result : Verdict) :=
  (Traverse H d nodes 21 xs 0 ks none ∧ result = .Err .Parse) ∨
  ∃ y l, Traverse H d nodes 21 xs 0 ks (some ([y],l)) ∧ y.key = 0#u32 ∧
    Authenticated H d xs ks y ∧ 32 ∣ l ∧ l ≤ nodes.1.val.length ∧
    result = verdict d r q nodes y l

theorem prepared_loop (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest)
    (ix : Keys) (src : Bank) (n : Usize) (nodes : Slots) (xs : List Cell)
    (ready : Prepared d ix src n nodes xs) (v : PrefixedNode) (t : tag v) :
    ∃ i a m b l z ks, stages d s n 0#usize src (Array.repeat 21#usize v,Array.repeat 21#usize v)
      nodes ix v 0#usize = Result.ok (i,a,m,b,l,z) ∧
      ((z ≠ TREE_LEVELS ∧ Traverse H d nodes 21 xs 0 ks none) ∨
       ∃ y, z = TREE_LEVELS ∧ m = 1#usize ∧ get21 i 0#usize = 0#u32 ∧ Holds d b 0#usize y ∧
         Traverse H d nodes 21 xs 0 ks (some ([y],l.val)) ∧ y.key = 0#u32 ∧
         Authenticated H d xs ks y ∧ 32 ∣ l.val ∧ l.val ≤ nodes.1.val.length) := by
  obtain ⟨sp,ord,range,tags,pos,hn,safe,_⟩ := ready
  obtain ⟨i,a,m,b,l,z,ks,r,run,h,post⟩ := traversal H hash d s n 0#usize src _ nodes ix v 0#usize
    xs sp ord hn t tags (repeated_tag d v t) safe (Nat.zero_le _) 21 (by simp)
  refine ⟨_,_,_,_,_,_,ks,run,?_⟩
  have live : xs ≠ [] := by
    rintro rfl
    exact (ne_of_lt (show 0#usize < n from pos)) sp
  cases r with
  | none => exact Or.inl ⟨by rw [TREE_LEVELS]; exact ne_of_lt (show z < 21#usize from post),h⟩
  | some q =>
    obtain ⟨ys,k⟩ := q
    obtain ⟨e,rfl,hk,_,st⟩ := post
    obtain ⟨div,y,rfl,ey⟩ := at_top h ord range live
    obtain ⟨em,ei,p⟩ := top_span st ey
    exact Or.inr ⟨y,by rw [TREE_LEVELS]; exact UScalar.val_eq_imp _ _ e,em,ei,p,h,ey,
      all_paths h ord,div,hk⟩

#print axioms copied_read
#print axioms prepared_loop
end
end V2.Refine
