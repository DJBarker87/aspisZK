import Path

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def AtNode (log : Trace) (ix : Keys) (dst : Buffer) (w : Usize)
    (idx level : ℕ) (data : Bytes) : Prop :=
  (get21 ix w).val = idx / 2^level ∧
  ∃ d, Prefixed (get21 dst w) d ∧ Checked log d (Strict.Run.path idx level) data

theorem get_after_put {α : Type} [Inhabited α] (a : Array α 21#usize) (i : Usize)
    (x : α) (hi : i.val < 21) : get21 (put a i x) i = x := by
  have e : i.val < a.val.length := by rw [a.property]; exact hi
  rw [get21,put,Array.set_val_eq,List.getElem?_eq_getElem (by rw [List.length_set]; exact e),
    List.getElem_set_self]
  rfl

theorem store_checked {log : Trace} {idx level : ℕ} {data : Bytes}
    (dst : Buffer) (ix : Keys) (w : Usize) (hw : w.val < 21) (ht : tag (get21 dst w))
    (cur : U32) (pos : cur.val = idx / 2^level) (d : Block)
    (checked : Checked log (value d) (Strict.Run.path idx (level+1)) data) :
    AtNode log (put ix w (parent cur)) (put dst w (replaceD (get21 dst w) d))
      w idx (level+1) data := by
  rw [AtNode,get_after_put _ _ _ hw,get_after_put _ _ _ hw,parent_val,pos,
    pow_succ,← Nat.div_div_eq_div_mul]
  exact ⟨rfl,_,write_prefixed _ _ ht,checked⟩

theorem lone_checked (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Buffer) (nodes : Slice U8) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (hk : k.val + 32 ≤ nodes.val.length) (a b : Digest)
    (ha : Prefixed (get21 src i) a) (hb : bytes ((nodes.val.drop k.val).take 32) = octets b)
    (ht : tag buf) (tagged : tag (get21 dst w)) (log : Trace) (idx level : ℕ) (data : Bytes)
    (pos : (get21 ix i).val = idx / 2^level)
    (child : Checked log a (Strict.Run.path idx level) data)
    (hit : event H (sideKey (get21 ix i) a b) ∈ log) :
    ∃ ix' buf' dst', parent_level_loop.body sha s n (Slice.len nodes) src nodes ix k buf dst i w =
      Result.ok (.cont (ix', nextAt k, buf',dst',inc i,inc w)) ∧
      tag buf' ∧ AtNode log ix' dst' w idx (level+1) data := by
  obtain ⟨buf',tag',e⟩ := lone H hash s n k src dst nodes ix buf i w hw hn hi alone hk a b ha hb ht
  exact ⟨_,_,_,e,tag',store_checked dst ix w hw tagged _ pos _ (path_step _ pos hit child)⟩

theorem paired_checked (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Buffer) (nodes : Slice U8) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n) (hj : inc i < n)
    (same : parent (get21 ix (inc i)) = parent (get21 ix i)) (a b : Digest)
    (ha : Prefixed (get21 src i) a) (hb : Prefixed (get21 src (inc i)) b)
    (lt : (get21 ix i).val < (get21 ix (inc i)).val)
    (tagged : tag (get21 dst w)) (log : Trace) (x y level : ℕ) (u v : Bytes)
    (px : (get21 ix i).val = x / 2^level) (py : (get21 ix (inc i)).val = y / 2^level)
    (left : Checked log a (Strict.Run.path x level) u)
    (right : Checked log b (Strict.Run.path y level) v)
    (hit : event H (branch a b) ∈ log) :
    ∃ ix' dst', parent_level_loop.body sha s n (Slice.len nodes) src nodes ix k buf dst i w =
      Result.ok (.cont (ix',k,buf,dst',Usize.wrapping_add i 2#usize,inc w)) ∧
      AtNode log ix' dst' w x (level+1) u ∧ AtNode log ix' dst' w y (level+1) v := by
  have e := paired H hash s n k src dst nodes ix buf i w hw hn hi hj same a b ha hb
  obtain ⟨ev,od,_⟩ := paired_keys _ _ lt same
  have l : event H (sideKey (get21 ix i) a b) ∈ log := by simpa [sideKey,ev]
  have r : event H (sideKey (get21 ix (inc i)) b a) ∈ log := by simpa [sideKey,od]
  have c := store_checked dst ix w hw tagged _ px _ (path_step _ px l left)
  have d := store_checked dst ix w hw tagged _ py _ (path_step _ py r right)
  rw [sideKey,ite_eq_left ev] at c
  simp only [sideKey,od,one_ne_zero,↓reduceIte,same] at d
  exact ⟨_,_,e,c,d⟩

#print axioms get_after_put
#print axioms store_checked
#print axioms lone_checked
#print axioms paired_checked
end
end V2.Refine
