import Parent

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify

def sideKey (cur : U32) (child sibling : Digest) :=
  if cur.val % 2 = 0 then branch child sibling else branch sibling child

theorem lone (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Buffer) (nodes : Slice U8) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (hk : k.val + 32 ≤ nodes.val.length) (a b : Digest)
    (ha : Prefixed (get21 src i) a) (hb : bytes ((nodes.val.drop k.val).take 32) = octets b)
    (ht : tag buf) :
    ∃ buf', tag buf' ∧ parent_level_loop.body sha s n (Slice.len nodes) src nodes ix k buf dst i w =
      Result.ok (.cont (put ix w (parent (get21 ix i)), nextAt k, buf',
        put dst w (replaceD (get21 dst w) (H (sideKey (get21 ix i) a b))),inc i,inc w)) := by
  have h1 : i.val < 21 := lt_of_lt_of_le hi hn
  obtain ⟨out,ho⟩ := digest_slot (get21 dst w)
  obtain ⟨hk',sib,es,rs,ls⟩ := sibling_read nodes k hk
  have inb : ¬ nextAt k > Slice.len nodes := not_lt.mpr (show (nextAt k).val ≤ nodes.val.length by
    rw [hk']; exact hk)
  have bs : bytes sib.val = octets b := by rw [rs,hb]
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts o =
        Result.ok (H (keyBytes parts)) := hash parts
  unfold inc parent nextAt at *
  by_cases h : (get21 ix i).val % 2 = 0
  · obtain ⟨l,el,rl⟩ := read_left _ a ha
    refine ⟨buf,ht,?_⟩
    by_cases hj : Usize.wrapping_add i 1#usize < n
    · have h2 : (Usize.wrapping_add i 1#usize).val < 21 := lt_of_lt_of_le hj hn
      have diff := alone hj
      simp only [parent_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
        get_ok _ _ h2,get_mut _ _ hw,ho,bind_ok,bind_lift,diff,inb,es,parity,
        h,el,call,key_two,rl,bs,put_ok _ _ _ hw,sideKey,branch,List.append_assoc]
    · simp only [parent_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
        get_mut _ _ hw,ho,bind_ok,bind_lift,inb,es,parity,
        h,el,call,key_two,rl,bs,put_ok _ _ _ hw,sideKey,branch,List.append_assoc]
  · obtain ⟨r,er,rr⟩ := read_right _ a ha
    obtain ⟨u,back,eu,ec,eb⟩ := copy_sibling buf sib ls
    have tag' : tag (back sib) := by
      unfold tag
      rw [eb,List.take_append_of_le_length (by simp),List.take_take,min_self]
      exact ht
    have pref : Prefixed (back sib) b := by
      rw [Prefixed,eb,List.drop_append_of_le_length (by simp)]
      unfold tag bytes at *
      rw [List.map_append,ht,bs]
    obtain ⟨l,el,rl⟩ := read_left _ b pref
    refine ⟨back sib,tag',?_⟩
    by_cases hj : Usize.wrapping_add i 1#usize < n
    · have h2 : (Usize.wrapping_add i 1#usize).val < 21 := lt_of_lt_of_le hj hn
      have diff := alone hj
      simp only [parent_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
        get_ok _ _ h2,get_mut _ _ hw,ho,bind_ok,bind_lift,diff,inb,es,parity,
        h,er,rr,eu,ec,el,rl,call,key_two,put_ok _ _ _ hw,sideKey,branch,List.append_assoc]
    · simp only [parent_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
        get_mut _ _ hw,ho,bind_ok,bind_lift,inb,es,parity,
        h,er,rr,eu,ec,el,rl,call,key_two,put_ok _ _ _ hw,sideKey,branch,List.append_assoc]

#print axioms lone
end
end V2.Refine
