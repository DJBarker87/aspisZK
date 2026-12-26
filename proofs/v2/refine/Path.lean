import Sibling

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify

theorem truncated (s : SolanaDigest) (n k : Usize) (src dst : Buffer) (nodes : Slice U8)
    (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (short : nextAt k > Slice.len nodes) :
    ∃ dst', parent_level_loop.body sha s n (Slice.len nodes) src nodes ix k buf dst i w =
      Result.ok (.done (ix,k,buf,dst',i,w)) := by
  have h1 : i.val < 21 := lt_of_lt_of_le hi hn
  obtain ⟨out,ho⟩ := digest_slot (get21 dst w)
  refine ⟨put dst w (replaceD (get21 dst w) out),?_⟩
  unfold inc parent nextAt at *
  by_cases hj : Usize.wrapping_add i 1#usize < n
  · have h2 : (Usize.wrapping_add i 1#usize).val < 21 := lt_of_lt_of_le hj hn
    have diff := alone hj
    simp only [parent_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_ok _ _ h2,get_mut _ _ hw,ho,bind_ok,bind_lift,diff,short]
  · simp only [parent_level_loop.body,Aeneas.Std.uncurry,hi,hj,↓reduceIte,get_ok _ _ h1,
      get_mut _ _ hw,ho,bind_ok,bind_lift,short]

theorem path_step {H : Bytes → Block} {log : Trace} {a b : Digest}
    {data : Bytes} {idx level : ℕ} (cur : U32) (pos : cur.val = idx / 2^level)
    (hit : event H (sideKey cur a b) ∈ log)
    (child : Checked log a (Strict.Run.path idx level) data) :
    Checked log (value (H (sideKey cur a b))) (Strict.Run.path idx (level+1)) data := by
  rw [Strict.Run.path,← pos]
  by_cases h : cur.val % 2 = 0
  · rw [sideKey,ite_eq_left h] at hit ⊢
    exact checked_parent _ hit (by simpa [h])
  · have h' : cur.val % 2 = 1 := by omega
    rw [sideKey,ite_eq_right h] at hit ⊢
    exact checked_parent _ hit (by simpa [h'])

theorem paired_keys (x y : U32) (lt : x.val < y.val) (eq : parent y = parent x) :
    x.val % 2 = 0 ∧ y.val % 2 = 1 ∧ y.val = x.val + 1 := by
  have e := congrArg UScalar.val eq
  rw [parent_val,parent_val] at e
  omega

def climb (H : Bytes → Block) (idx : ℕ) (leafHash : Digest) (sib : ℕ → Digest) :
    ℕ → Digest
  | 0 => leafHash
  | n+1 =>
    let a := climb H idx leafHash sib n
    let b := sib n
    value (H (if idx / 2^n % 2 = 0 then branch a b else branch b a))

theorem path_checked (H : Bytes → Block) (log : Trace) (idx : ℕ) (data : Bytes)
    (sib : ℕ → Digest) (keys : ℕ → U32) (n : ℕ)
    (valid : leaf data) (first : event H data ∈ log)
    (pos : ∀ k < n, (keys k).val = idx / 2^k)
    (hits : ∀ k < n, event H (sideKey (keys k)
      (climb H idx (value (H data)) sib k) (sib k)) ∈ log) :
    Checked log (climb H idx (value (H data)) sib n) (Strict.Run.path idx n) data := by
  induction n with
  | zero =>
    rw [climb,Strict.Run.path,Checked]
    exact ⟨valid,first⟩
  | succ n ih =>
    have c := ih (fun k h => pos k (by omega)) (fun k h => hits k (by omega))
    have e := path_step (keys n) (pos n (by omega)) (hits n (by omega)) c
    simpa only [climb,sideKey,pos n (by omega)] using e

#print axioms truncated
#print axioms path_step
#print axioms paired_keys
#print axioms path_checked
end
end V2.Refine
