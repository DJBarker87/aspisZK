import Frontier
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem double_join (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n) (hj : inc i < n)
    (same : parent (get21 ix (inc i)) = parent (get21 ix i)) (x y : Cell)
    (ha : Holds true src i x) (hb : Holds true src (inc i) y) :
    let out := storeNode true dst w (H (branch x.a y.a)) (H (branch x.b y.b))
    parent_pair_level_loop.body sha s n (Slice.len nodes.1) src.1 nodes.1 src.2 nodes.2
      ix k buf dst.1 dst.2 i w =
      Result.ok (.cont (put ix w (parent (get21 ix i)),k,buf,out.1,out.2,
        Usize.wrapping_add i 2#usize,inc w)) := by
  have h1 : i.val < 21 := lt_of_lt_of_le hi hn
  obtain ⟨o,ho⟩ := digest_slot (get21 dst.1 w)
  obtain ⟨p,hp⟩ := digest_slot (get21 dst.2 w)
  have call (parts : Slice (Slice U8)) (u : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts u =
        Result.ok (H (keyBytes parts)) := hash parts
  have h2 : (inc i).val < 21 := lt_of_lt_of_le hj hn
  obtain ⟨l,el,rl⟩ := read_left _ _ ha.1
  obtain ⟨r,er,rr⟩ := read_right _ _ hb.1
  obtain ⟨u,eu,ru⟩ := read_left _ _ (ha.2 rfl)
  obtain ⟨v,ev,rv⟩ := read_right _ _ (hb.2 rfl)
  unfold inc parent at *
  simp only [parent_pair_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,bind_ok,bind_lift,get_ok _ _ h2,same,el,er,eu,ev,call,key_two,
      rl,rr,ru,rv,put_ok _ _ _ hw,branch,List.append_assoc,storeNode]

theorem double_short (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (short : nextAt k > Slice.len nodes.1) :
    ∃ u v, parent_pair_level_loop.body sha s n (Slice.len nodes.1) src.1 nodes.1 src.2 nodes.2
      ix k buf dst.1 dst.2 i w = Result.ok (.done (ix,k,buf,u,v,i,w)) := by
  have h1 : i.val < 21 := lt_of_lt_of_le hi hn
  obtain ⟨o,ho⟩ := digest_slot (get21 dst.1 w)
  obtain ⟨p,hp⟩ := digest_slot (get21 dst.2 w)
  refine ⟨put dst.1 w (replaceD (get21 dst.1 w) o),put dst.2 w (replaceD (get21 dst.2 w) p),?_⟩
  unfold inc parent nextAt at *
  by_cases hj : Usize.wrapping_add i 1#usize < n
  · have h2 : (inc i).val < 21 := lt_of_lt_of_le hj hn
    simp only [parent_pair_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,bind_ok,bind_lift,get_ok _ _ h2,alone hj,short]
  · simp only [parent_pair_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,bind_ok,bind_lift,short]

theorem fill_left (buf : PrefixedNode) (ht : tag buf) (sib : Slice U8) (len : sib.val.length = 32)
    (b : Digest) (bs : bytes sib.val = octets b) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) buf {start := 8#usize,«end» := 40#usize}
      = Result.ok (a,back) ∧ core.slice.Slice.copy_from_slice core.marker.CopyU8 a sib = Result.ok sib ∧
      tag (back sib) ∧ Prefixed (back sib) b := by
  obtain ⟨a,back,eu,ec,eb⟩ := copy_sibling buf sib len
  refine ⟨_,_,eu,ec,?_,?_⟩
  · rw [tag,eb,List.take_append_of_le_length (by simp),List.take_take,min_self]
    exact ht
  · rw [Prefixed,eb,List.drop_append_of_le_length (by simp)]
    unfold tag bytes at *
    rw [List.map_append,ht,bs]

#print axioms double_join
#print axioms double_short
#print axioms fill_left
end
end V2.Refine
