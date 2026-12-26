import Sweep
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def Safe (nodes : Slots) :=
  nodes.1.val.length = nodes.2.val.length ∧ nodes.1.val.length + 32 < 2^UScalarTy.Usize.numBits

theorem alone_read {d : Bool} {ix : Keys} {src : Bank} {n i : Usize} {x : Cell} {xs : List Cell}
    (e : get21 ix i = x.key) (t : Span d ix src n (inc i) xs) (h : Alone x xs) :
    inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i) := by
  intro hj
  cases xs with
  | nil => exact (ne_of_lt hj (show inc i = n from t)).elim
  | cons y ys => rw [e,t.2.1]; exact h y ys rfl

theorem iteration (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (x : Cell) (xs : List Cell) (span : Span d ix src n i (x::xs))
    (hn : n.val ≤ 21) (wi : w.val ≤ i.val) (ht : tag buf)
    (safe : Safe nodes) (hk : k.val ≤ nodes.1.val.length) :
    (Alone x xs ∧ nodes.1.val.length < k.val+32 ∧
      ∃ out, drive d s n k src dst nodes ix buf i w = Result.ok (ix,k,buf,out,i,w)) ∨
    ∃ ys, ∃ l : Usize, ∃ a b, ∃ j : Usize, ∃ v, Hop nodes x k.val xs ys l.val a b ∧
      tag v ∧ (inc w).val ≤ j.val ∧ l.val ≤ nodes.1.val.length ∧
      Span d (put ix w (parent x.key)) src n j ys ∧
      drive d s n k src dst nodes ix buf i w = drive d s n l src (storeNode d dst w (H a) (H b))
        nodes (put ix w (parent x.key)) v j (inc w) := by
  obtain ⟨hi,e,ha,tail⟩ := span
  have hw : w.val < 21 := lt_of_le_of_lt wi (lt_of_lt_of_le hi hn)
  have wi' : (inc w).val ≤ (inc i).val := by rw [inc,inc,next_val i n hi,next_val w 21#usize hw]; omega
  have lt : w.val < (inc i).val := by rw [inc,next_val i n hi]; omega
  by_cases alone : Alone x xs
  · have diff := alone_read e tail alone
    by_cases small : k.val+32 ≤ nodes.1.val.length
    · have small' : k.val+32 ≤ nodes.2.val.length := safe.1 ▸ small
      obtain ⟨a,ea⟩ := sibling_value nodes.1 k small
      obtain ⟨b,eb⟩ := sibling_value nodes.2 k small'
      obtain ⟨v,tv,r⟩ := drive_lone H hash d s n k src dst nodes ix buf i w hw hn hi
        diff small small' x a b ha ea eb ht
      rw [e] at r
      have len := (sibling_read nodes.1 k small).1
      exact Or.inr ⟨xs,nextAt k,_,_,inc i,v,len.symm ▸ Hop.single alone small ea eb,tv,wi',
        len.symm ▸ small,span_put tail lt _,r⟩
    · have sh : nextAt k > Slice.len nodes.1 := by
        change nodes.1.val.length < (nextAt k).val
        have := safe.2
        rw [nextAt,Usize.wrapping_add_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq,
          Nat.mod_eq_of_lt (by omega)]
        omega
      exact Or.inl ⟨alone,by omega,drive_short d s n k src dst nodes ix buf i w hw hn hi diff sh⟩
  · unfold Alone at alone
    push Not at alone
    obtain ⟨y,ys,rfl,same⟩ := alone
    obtain ⟨hj,f,hb,rest⟩ := tail
    have eq : parent (get21 ix (inc i)) = parent (get21 ix i) := by rw [e,f,same]
    have r := drive_join H hash d s n k src dst nodes ix buf i w hw hn hi hj eq x y ha hb
    rw [e] at r
    have j : (inc (inc i)).val = (inc i).val + 1 := next_val _ n hj
    exact Or.inr ⟨ys,k,_,_,inc (inc i),buf,.both same,ht,by omega,hk,span_put rest (by omega) _,r⟩

#print axioms alone_read
#print axioms iteration
end
end V2.Refine
