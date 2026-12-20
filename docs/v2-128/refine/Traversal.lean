import Swap
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

inductive Traverse (H : Bytes → Block) (d : Bool) (nodes : Slots) :
    ℕ → List Cell → ℕ → List Bytes → Answer → Prop where
  | endTree {xs k} : Traverse H d nodes 0 xs k [] (some (xs,k))
  | short {n xs k ks} (step : Sweep H d nodes xs k ks none) :
      Traverse H d nodes (n+1) xs k ks none
  | next {n xs k ks ys l ts r} (step : Sweep H d nodes xs k ks (some (ys,l)))
      (tail : Traverse H d nodes n ys l ts r) :
      Traverse H d nodes (n+1) xs k (ks ++ ts) r

theorem traversal (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (lev : Usize)
    (xs : List Cell) (span : Span d ix src n 0#usize xs) (ord : Sorted xs)
    (hn : n.val ≤ 21) (ht : tag buf) (t : Tagged d src) (tags : Tagged d dst)
    (safe : Safe nodes) (hk : k.val ≤ nodes.1.val.length) (depth : ℕ) (len : lev.val + depth = 21) :
    ∃ ix' a m b l z ks r, stages d s n k src dst nodes ix buf lev = Result.ok (ix',a,m,b,l,z) ∧
      Traverse H d nodes depth xs k.val ks r ∧
      match r with
      | none => z.val < 21
      | some (ys,u) => z.val = 21 ∧ u = l.val ∧ u ≤ nodes.1.val.length ∧
          m.val ≤ 21 ∧ Span d ix' b m 0#usize ys := by
  induction depth generalizing n k src dst ix buf lev xs with
  | zero =>
    have endLev : lev.val = 21 := by omega
    exact ⟨_,_,_,_,_,_,_,_,stages_end d s n k src dst nodes ix buf lev endLev,
      .endTree,endLev,rfl,hk,hn,span⟩
  | succ depth ih =>
    have live : lev.val < 21 := by omega
    obtain ⟨u,l,v,out,j,m,ks,r,run,h,post⟩ :=
      sweep_loop H hash d s n k src dst nodes ix buf 0#usize 0#usize xs span ord hn le_rfl ht tags safe hk
    rw [stages_step d s n k src dst nodes ix buf lev live u l v out j m run]
    cases r with
    | none =>
      rw [ite_eq_right (show j ≠ n from post)]
      exact ⟨_,_,_,_,_,_,_,_,rfl,.short h,live⟩
    | some q =>
      obtain ⟨ys,k'⟩ := q
      obtain ⟨jn,rfl,_,hm,hl,tv,to',sp⟩ := post
      rw [ite_eq_left jn]
      have order := (sweep_order h ord ys l.val rfl).1
      have len' : (inc lev).val + depth = 21 := by rw [inc,next_val lev 21#usize live]; omega
      obtain ⟨i,a,p,b,k',z,ts,r',e,tr,post'⟩ := ih m l out src u v (inc lev) ys sp order hm tv to' t hl len'
      exact ⟨_,_,_,_,_,_,_,_,e,.next h tr,post'⟩

theorem traverse_order {H : Bytes → Block} {d : Bool} {nodes : Slots} {depth k : ℕ}
    {xs : List Cell} {keys : List Bytes} {r : Answer} (h : Traverse H d nodes depth xs k keys r)
    (ord : Sorted xs) : ∀ ys l, r = some (ys,l) →
      Sorted ys ∧ (∀ z ∈ ys, ∃ x ∈ xs, z.key.val = x.key.val / 2^depth) := by
  induction h with
  | endTree =>
    intro ys l e
    cases e
    exact ⟨ord,fun z hz => ⟨z,hz,by simp⟩⟩
  | short => simp
  | @next n xs k ks ys l ts r step _ ih =>
    obtain ⟨sorted,mem⟩ := sweep_order step ord ys l rfl
    intro result offset eq
    obtain ⟨o,m⟩ := ih sorted result offset eq
    refine ⟨o,fun z hz => ?_⟩
    obtain ⟨y,hy,ey⟩ := m z hz
    obtain ⟨x,hx,ex⟩ := mem y hy
    exact ⟨x,hx,by rw [ey,ex,Nat.div_div_eq_div_mul,pow_succ']⟩

#print axioms traversal
#print axioms traverse_order
end
end V2.Refine
