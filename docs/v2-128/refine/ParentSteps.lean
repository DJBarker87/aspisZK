import ParentTrace
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 600000 in
theorem traced_paired (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Buffer) (nodes : Slice U8) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n) (hj : inc i < n)
    (same : parent (get21 ix (inc i)) = parent (get21 ix i)) (a b : Digest)
    (ha : Prefixed (get21 src i) a) (hb : Prefixed (get21 src (inc i)) b) :
    Returns H (Observed.parent_level_loop_body s n (Slice.len nodes) src nodes ix k buf dst i w)
      (.cont (put ix w (parent (get21 ix i)), k, buf,
        put dst w (replaceD (get21 dst w) (H (branch a b))),
        Usize.wrapping_add i 2#usize,inc w)) [branch a b] := by
  have h1 : i.val < 21 := lt_of_lt_of_le hi hn
  have h2 : (inc i).val < 21 := lt_of_lt_of_le hj hn
  obtain ⟨out,ho⟩ := digest_slot (get21 dst w)
  obtain ⟨l,el,rl⟩ := read_left _ a ha
  obtain ⟨r,er,rr⟩ := read_right _ b hb
  unfold inc parent at *
  simp only [Aeneas.Std.uncurry,Observed.parent_level_loop_body,hi,hj,↓reduceIte,get_ok _ _ h1,get_ok _ _ h2,
    get_mut _ _ hw,ho,plan_lift_ok,Aeneas.Std.lift,plan_return,plan_assoc,returns_pure,and_self,and_true,true_and,same,el,er,into_cons hash,key_two,rl,rr,
    put_ok _ _ _ hw,branch,List.append_assoc]

set_option maxHeartbeats 600000 in
theorem traced_lone (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Buffer) (nodes : Slice U8) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (hk : k.val + 32 ≤ nodes.val.length) (a b : Digest)
    (ha : Prefixed (get21 src i) a) (hb : bytes ((nodes.val.drop k.val).take 32) = octets b)
    (ht : tag buf) :
    ∃ buf', tag buf' ∧ Returns H (Observed.parent_level_loop_body s n (Slice.len nodes) src nodes ix k buf dst i w)
      (.cont (put ix w (parent (get21 ix i)), nextAt k, buf',
        put dst w (replaceD (get21 dst w) (H (sideKey (get21 ix i) a b))),inc i,inc w)) [sideKey (get21 ix i) a b] := by
  have h1 : i.val < 21 := lt_of_lt_of_le hi hn
  obtain ⟨out,ho⟩ := digest_slot (get21 dst w)
  obtain ⟨hk',sib,es,rs,ls⟩ := sibling_read nodes k hk
  have inb : ¬ nextAt k > Slice.len nodes := not_lt.mpr (show (nextAt k).val ≤ nodes.val.length by
    rw [hk']; exact hk)
  have bs : bytes sib.val = octets b := by rw [rs,hb]
  unfold inc parent nextAt at *
  by_cases h : (get21 ix i).val % 2 = 0
  · obtain ⟨l,el,rl⟩ := read_left _ a ha
    refine ⟨buf,ht,?_⟩
    by_cases hj : Usize.wrapping_add i 1#usize < n
    · have h2 : (Usize.wrapping_add i 1#usize).val < 21 := lt_of_lt_of_le hj hn
      have diff := alone hj
      simp only [Observed.parent_level_loop_body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
        get_ok _ _ h2,get_mut _ _ hw,ho,plan_lift_ok,Aeneas.Std.lift,plan_return,plan_assoc,returns_pure,and_self,and_true,true_and,diff,inb,es,parity,
        h,el,into_cons hash,key_two,rl,bs,put_ok _ _ _ hw,sideKey,branch,List.append_assoc]
    · simp only [Observed.parent_level_loop_body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
        get_mut _ _ hw,ho,plan_lift_ok,Aeneas.Std.lift,plan_return,plan_assoc,returns_pure,and_self,and_true,true_and,inb,es,parity,
        h,el,into_cons hash,key_two,rl,bs,put_ok _ _ _ hw,sideKey,branch,List.append_assoc]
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
      simp only [Observed.parent_level_loop_body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
        get_ok _ _ h2,get_mut _ _ hw,ho,plan_lift_ok,Aeneas.Std.lift,plan_return,plan_assoc,returns_pure,and_self,and_true,true_and,diff,inb,es,parity,
        h,er,rr,eu,ec,el,rl,into_cons hash,key_two,put_ok _ _ _ hw,sideKey,branch,List.append_assoc]
    · simp only [Observed.parent_level_loop_body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
        get_mut _ _ hw,ho,plan_lift_ok,Aeneas.Std.lift,plan_return,plan_assoc,returns_pure,and_self,and_true,true_and,inb,es,parity,
        h,er,rr,eu,ec,el,rl,into_cons hash,key_two,put_ok _ _ _ hw,sideKey,branch,List.append_assoc]

set_option maxHeartbeats 600000 in
theorem traced_double_join (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n) (hj : inc i < n)
    (same : parent (get21 ix (inc i)) = parent (get21 ix i)) (x y : Cell)
    (ha : Holds true src i x) (hb : Holds true src (inc i) y) :
    let out := storeNode true dst w (H (branch x.a y.a)) (H (branch x.b y.b))
    Returns H (Observed.parent_pair_level_loop_body s n (Slice.len nodes.1) src.1 nodes.1 src.2 nodes.2
      ix k buf dst.1 dst.2 i w)
      (.cont (put ix w (parent (get21 ix i)),k,buf,out.1,out.2,
        Usize.wrapping_add i 2#usize,inc w)) [branch x.a y.a,branch x.b y.b] := by
  have h1 : i.val < 21 := lt_of_lt_of_le hi hn
  obtain ⟨o,ho⟩ := digest_slot (get21 dst.1 w)
  obtain ⟨p,hp⟩ := digest_slot (get21 dst.2 w)
  have h2 : (inc i).val < 21 := lt_of_lt_of_le hj hn
  obtain ⟨l,el,rl⟩ := read_left _ _ ha.1
  obtain ⟨r,er,rr⟩ := read_right _ _ hb.1
  obtain ⟨u,eu,ru⟩ := read_left _ _ (ha.2 rfl)
  obtain ⟨v,ev,rv⟩ := read_right _ _ (hb.2 rfl)
  unfold inc parent at *
  simp only [Observed.parent_pair_level_loop_body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,plan_lift_ok,Aeneas.Std.lift,plan_return,plan_assoc,returns_pure,and_self,and_true,true_and,get_ok _ _ h2,same,el,er,eu,ev,into_cons hash,key_two,
      rl,rr,ru,rv,put_ok _ _ _ hw,branch,List.append_assoc,storeNode]

set_option maxHeartbeats 600000 in
theorem traced_double_lone (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (hk : k.val+32 ≤ nodes.1.val.length) (hk' : k.val+32 ≤ nodes.2.val.length)
    (x : Cell) (a b : Digest) (ha : Holds true src i x)
    (hb : bytes ((nodes.1.val.drop k.val).take 32) = octets a)
    (hc : bytes ((nodes.2.val.drop k.val).take 32) = octets b)
    (ht : tag buf) :
    let out := storeNode true dst w (H (sideKey (get21 ix i) x.a a)) (H (sideKey (get21 ix i) x.b b))
    ∃ buf', tag buf' ∧ Returns H (Observed.parent_pair_level_loop_body s n (Slice.len nodes.1)
      src.1 nodes.1 src.2 nodes.2 ix k buf dst.1 dst.2 i w)
      (.cont (put ix w (parent (get21 ix i)),nextAt k,buf',out.1,out.2,inc i,inc w)) [sideKey (get21 ix i) x.a a,sideKey (get21 ix i) x.b b] := by
  have h1 : i.val < 21 := lt_of_lt_of_le hi hn
  obtain ⟨o,ho⟩ := digest_slot (get21 dst.1 w)
  obtain ⟨p,hp⟩ := digest_slot (get21 dst.2 w)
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
      simp only [Observed.parent_pair_level_loop_body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,plan_lift_ok,Aeneas.Std.lift,plan_return,plan_assoc,returns_pure,and_self,and_true,true_and,get_ok _ _ h2,alone hj,inb,es,et,parity,h,
        el,rl,eu,ru,into_cons hash,key_two,bs,bt,put_ok _ _ _ hw,sideKey,branch,List.append_assoc,storeNode]
    · simp only [Observed.parent_pair_level_loop_body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,plan_lift_ok,Aeneas.Std.lift,plan_return,plan_assoc,returns_pure,and_self,and_true,true_and,inb,es,et,parity,h,
        el,rl,eu,ru,into_cons hash,key_two,bs,bt,put_ok _ _ _ hw,sideKey,branch,List.append_assoc,storeNode]
  · obtain ⟨r,er,rr⟩ := read_right _ _ ha.1
    obtain ⟨v,ev,rv⟩ := read_right _ _ (ha.2 rfl)
    obtain ⟨c,back,ec,fc,tc,pc⟩ := fill_left buf ht sib ls a bs
    obtain ⟨d,back',ed,fd,td,pd⟩ := fill_left _ tc sib' lt b bt
    obtain ⟨l,el,rl⟩ := read_left _ _ pc
    obtain ⟨u,eu,ru⟩ := read_left _ _ pd
    refine ⟨_,td,?_⟩
    by_cases hj : Usize.wrapping_add i 1#usize < n
    · have h2 : (inc i).val < 21 := lt_of_lt_of_le hj hn
      simp only [Observed.parent_pair_level_loop_body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,plan_lift_ok,Aeneas.Std.lift,plan_return,plan_assoc,returns_pure,and_self,and_true,true_and,get_ok _ _ h2,alone hj,inb,es,et,parity,h,
        er,rr,ev,rv,ec,fc,ed,fd,el,rl,eu,ru,into_cons hash,key_two,bs,bt,put_ok _ _ _ hw,sideKey,branch,List.append_assoc,storeNode]
    · simp only [Observed.parent_pair_level_loop_body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,hp,plan_lift_ok,Aeneas.Std.lift,plan_return,plan_assoc,returns_pure,and_self,and_true,true_and,inb,es,et,parity,h,
        er,rr,ev,rv,ec,fc,ed,fd,el,rl,eu,ru,into_cons hash,key_two,bs,bt,put_ok _ _ _ hw,sideKey,branch,List.append_assoc,storeNode]

#print axioms traced_paired
#print axioms traced_lone
#print axioms traced_double_join
#print axioms traced_double_lone
end
end V2.Refine
