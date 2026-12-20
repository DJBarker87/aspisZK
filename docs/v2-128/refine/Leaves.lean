import LeafBytes
import P9.Wire

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def leafKeys (x : Bytes) : Bytes × Bytes × Bytes :=
  ([0x10,0x71] ++ x.take 512 ++ slice x 672 32,
   [0x10,0xf1] ++ slice x 512 160 ++ slice x 704 32,
   [0x10,0x72] ++ slice x 736 192)

theorem leaf_hashes (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest)
    (q : Slice U8) (hq : q.val.length = 928) (out : Block) :
    let keys := leafKeys (bytes q.val)
    batch_leaf_into_f5 sha s 0#usize q out = Result.ok (H keys.1) ∧
    batch_leaf_into_f5 sha s 1#usize q out = Result.ok (H keys.2.1) ∧
    batch_leaf_into_f5 sha s 2#usize q out = Result.ok (H keys.2.2) := by
  have head : ∃ u, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      q { «end» := 512#usize } = Result.ok u ∧ bytes u.val = (bytes q.val).take 512 := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,Slice.length,hq,bytes]
  obtain ⟨a,ea,va⟩ := head
  obtain ⟨b,eb,vb⟩ := leaf_slice q 672#usize 704#usize (by decide) (by rw [hq]; decide)
  obtain ⟨c,ec,vc⟩ := leaf_slice q 512#usize 672#usize (by decide) (by rw [hq]; decide)
  obtain ⟨u,eu,vu⟩ := leaf_slice q 704#usize 736#usize (by decide) (by rw [hq]; decide)
  obtain ⟨v,ev,vv⟩ := leaf_slice q 736#usize 928#usize (by decide) (by rw [hq]; decide)
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts o =
        Result.ok (H (keyBytes parts)) := hash parts
  simp only [batch_leaf_into_f5,UScalar.ofNatCore_val_eq,first_len,second_len,fold_offset,folded_len,
    bind_ok,bind_lift,usize_wrapping_add_eq 512#usize 160#usize 672#usize (by decide),
    usize_wrapping_add_eq 672#usize 32#usize 704#usize (by decide),
    usize_wrapping_add_eq 672#usize 64#usize 736#usize (by decide),
    usize_wrapping_add_eq 736#usize 160#usize 896#usize (by decide),
    usize_wrapping_add_eq 896#usize 32#usize 928#usize (by decide),
    ea,eb,ec,eu,ev,call,key_three,key_two,va,vb,vc,vu,vv,aspis_core.r0.merkle.C1_TAG,
    aspis_core.r0.merkle.C2_TAG]
  exact ⟨rfl,rfl,rfl⟩

theorem leaf_format (x : Bytes) (len : x.length = 928) :
    leaf (leafKeys x).1 ∧ leaf (leafKeys x).2.1 ∧ leaf (leafKeys x).2.2 := by
  simp [leaf,leafKeys,slice,len]

theorem wire_leaves (x : Bytes) (j : Fin 21) :
    leafKeys (slice x (12952 + 928*j.val) 928) = openingsAt x j := by
  have shift (p i n : ℕ) (h : n ≤ 928-i) :
      slice (slice x p 928) i n = slice x (p+i) n := by
    rw [slice,slice,slice,List.drop_take,List.take_take,List.drop_drop,Nat.min_eq_left h]
  have join (p : ℕ) : slice x (p+736) 192 =
      slice x (p+736) 160 ++ slice x (p+896) 32 := by
    have e := List.take_append_drop 160 (slice x (p+736) 192)
    rw [slice,List.take_take,Nat.min_eq_left (by decide),List.drop_take,List.drop_drop] at e
    exact e.symm
  simp only [leafKeys,openingsAt,shift _ 672 32 (by decide),shift _ 512 160 (by decide),
    shift _ 704 32 (by decide),shift _ 736 192 (by decide),join,List.append_assoc]
  simp only [slice,List.take_take,Nat.min_eq_left (show 512 ≤ 928 by decide)]

#print axioms leaf_hashes
#print axioms leaf_format
#print axioms wire_leaves
end
end V2.Refine
