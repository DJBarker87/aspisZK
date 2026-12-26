import Double
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

set_option maxHeartbeats 600000 in
theorem double_lone (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (hk : k.val+32 ≤ nodes.1.val.length) (hk' : k.val+32 ≤ nodes.2.val.length)
    (x : Cell) (a b : Digest) (ha : Holds true src i x)
    (hb : bytes ((nodes.1.val.drop k.val).take 32) = octets a)
    (hc : bytes ((nodes.2.val.drop k.val).take 32) = octets b)
    (ht : tag buf) :
    let out := storeNode true dst w (H (sideKey (get21 ix i) x.a a)) (H (sideKey (get21 ix i) x.b b))
    ∃ buf', tag buf' ∧ parent_pair_level_loop.body sha s n (Slice.len nodes.1)
      src.1 nodes.1 src.2 nodes.2 ix k buf dst.1 dst.2 i w =
      Result.ok (.cont (put ix w (parent (get21 ix i)),nextAt k,buf',out.1,out.2,inc i,inc w)) := by
  have h1 : i.val < 21 := lt_of_lt_of_le hi hn
  obtain ⟨o,ho⟩ := digest_slot (get21 dst.1 w)
  obtain ⟨p,hp⟩ := digest_slot (get21 dst.2 w)
  have call (parts : Slice (Slice U8)) (u : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts u =
        Result.ok (H (keyBytes parts)) := hash parts
  obtain ⟨hk1,sib,es,rs,ls⟩ := sibling_read nodes.1 k hk
  obtain ⟨_,sib',et,rt,lt⟩ := sibling_read nodes.2 k hk'
  have inb : ¬ nextAt k > Slice.len nodes.1 := not_lt.mpr (show (nextAt k).val ≤ nodes.1.val.length by
    rw [hk1]; exact hk)
  have bs : bytes sib.val = octets a := by rw [rs,hb]
  have bt : bytes sib'.val = octets b := by rw [rt,hc]
  unfold inc parent nextAt at *
  by_cases h : (get21 ix i).val % 2 = 0
  · obtain ⟨l,el,rl⟩ := read_left _ _ ha.1
    obtain ⟨u,eu,ru⟩ := read_left _ _ (ha.2 rfl)
    refine ⟨buf,ht,?_⟩
    by_cases hj : Usize.wrapping_add i 1#usize < n
    · have h2 : (inc i).val < 21 := lt_of_lt_of_le hj hn
      simp only [parent_pair_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,bind_ok,bind_lift,get_ok _ _ h2,alone hj,inb,es,et,parity,h,
        el,rl,eu,ru,call,key_two,bs,bt,put_ok _ _ _ hw,sideKey,branch,List.append_assoc,storeNode]
    · simp only [parent_pair_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,bind_ok,bind_lift,inb,es,et,parity,h,
        el,rl,eu,ru,call,key_two,bs,bt,put_ok _ _ _ hw,sideKey,branch,List.append_assoc,storeNode]
  · obtain ⟨r,er,rr⟩ := read_right _ _ ha.1
    obtain ⟨v,ev,rv⟩ := read_right _ _ (ha.2 rfl)
    obtain ⟨c,back,ec,fc,tc,pc⟩ := fill_left buf ht sib ls a bs
    obtain ⟨d,back',ed,fd,td,pd⟩ := fill_left _ tc sib' lt b bt
    obtain ⟨l,el,rl⟩ := read_left _ _ pc
    obtain ⟨u,eu,ru⟩ := read_left _ _ pd
    refine ⟨_,td,?_⟩
    by_cases hj : Usize.wrapping_add i 1#usize < n
    · have h2 : (inc i).val < 21 := lt_of_lt_of_le hj hn
      simp only [parent_pair_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,bind_ok,bind_lift,get_ok _ _ h2,alone hj,inb,es,et,parity,h,
        er,rr,ev,rv,ec,fc,ed,fd,el,rl,eu,ru,call,key_two,bs,bt,put_ok _ _ _ hw,sideKey,branch,List.append_assoc,storeNode]
    · simp only [parent_pair_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,bind_ok,bind_lift,inb,es,et,parity,h,
        er,rr,ev,rv,ec,fc,ed,fd,el,rl,eu,ru,call,key_two,bs,bt,put_ok _ _ _ hw,sideKey,branch,List.append_assoc,storeNode]

#print axioms double_lone
end
end V2.Refine
