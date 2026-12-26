import ParentSteps
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def LevelRun (H : Bytes → Block) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (ix' : Keys) (l : Usize) (v : PrefixedNode) (out : Bank) (m : Usize) (ks : List Bytes) :=
  if d then
    Returns H (Observed.parent_pair_level_loop s ix n k buf (Slice.len nodes.1)
      src.1 dst.1 nodes.1 src.2 dst.2 nodes.2 i w) (ix',l,v,out.1,out.2,n,m) ks
  else
    Returns H (Observed.parent_level_loop s ix n k buf (Slice.len nodes.1)
      src.1 dst.1 nodes.1 i w) (ix',l,v,out.1,n,m) ks

theorem trace_hop {H : Bytes → Block} (h : SHA H) {d : Bool} (s : SolanaDigest)
    {n k : Usize} {src dst : Bank} {nodes : Slots} {ix : Keys} {buf : PrefixedNode}
    {i w : Usize} {x : Cell} {xs ys : List Cell} {l : ℕ} {a b : Bytes}
    (hop : Hop nodes x k.val xs ys l a b) (span : Span d ix src n i (x::xs))
    (hn : n.val ≤ 21) (wi : w.val ≤ i.val) (ht : tag buf) (safe : Safe nodes) :
    ∃ (j u : Usize) (v : PrefixedNode), u.val = l ∧ tag v ∧ (inc w).val ≤ j.val ∧
      Span d (put ix w (parent x.key)) src n j ys ∧
      ∀ ix' off tmp out m ks,
        LevelRun H d s n u src (storeNode d dst w (H a) (H b)) nodes
          (put ix w (parent x.key)) v j (inc w) ix' off tmp out m ks →
        LevelRun H d s n k src dst nodes ix buf i w ix' off tmp out m (calls d a b ++ ks) := by
  obtain ⟨hi,e,ha,tail⟩ := span
  have hw : w.val < 21 := lt_of_le_of_lt wi (lt_of_lt_of_le hi hn)
  have wi' : (inc w).val ≤ (inc i).val := by rw [inc,inc,next_val i n hi,next_val w 21#usize hw]; omega
  have lt : w.val < (inc i).val := by rw [inc,next_val i n hi]; omega
  cases hop with
  | @both y ys same =>
    obtain ⟨hj,f,hb,rest⟩ := tail
    have eq : parent (get21 ix (inc i)) = parent (get21 ix i) := by rw [e,f,same]
    have j : (inc (inc i)).val = (inc i).val + 1 := next_val _ n hj
    refine ⟨inc (inc i),k,buf,rfl,ht,by omega,span_put rest (by omega) _,?_⟩
    intro ix' off tmp out m ks run
    cases d
    · have step := traced_paired H h s n k src.1 dst.1 nodes.1 ix buf i w hw hn hi hj eq _ _ ha.1 hb.1
      rw [e,step_two i n hi hj] at step
      exact returns_cont h _ _ step run
    · have step := traced_double_join H h s n k src dst nodes ix buf i w hw hn hi hj eq x y ha hb
      rw [e,step_two i n hi hj] at step
      exact returns_cont h _ _ step run
  | @single xs a b alone small ea eb =>
    have diff := alone_read e tail alone
    have small' : k.val+32 ≤ nodes.2.val.length := safe.1 ▸ small
    have len := (sibling_read nodes.1 k small).1
    cases d
    · obtain ⟨v,tv,step⟩ := traced_lone H h s n k src.1 dst.1 nodes.1 ix buf i w hw hn hi
        diff small _ _ ha.1 ea ht
      rw [e] at step
      refine ⟨inc i,nextAt k,v,len,tv,wi',span_put tail lt _,?_⟩
      intro ix' off tmp out m ks run
      exact returns_cont h _ _ step run
    · obtain ⟨v,tv,step⟩ := traced_double_lone H h s n k src dst nodes ix buf i w hw hn hi
        diff small small' x a b ha ea eb ht
      rw [e] at step
      refine ⟨inc i,nextAt k,v,len,tv,wi',span_put tail lt _,?_⟩
      intro ix' off tmp out m ks run
      exact returns_cont h _ _ step run

#print axioms trace_hop
end
end V2.Refine
