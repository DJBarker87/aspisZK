import ParentSweep
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem trace_level {H : Bytes → Block} (h : SHA H) {d : Bool} (s : SolanaDigest)
    {nodes : Slots} {xs : List Cell} {offset : ℕ} {ks : List Bytes} {r : Answer}
    (sweep : Sweep H d nodes xs offset ks r) (safe : Safe nodes)
    {n : Usize} (hn : n.val ≤ 21) {src : Bank} {dst : Bank} {ix : Keys} {buf : PrefixedNode}
    {i w k : Usize} (span : Span d ix src n i xs) (wi : w.val ≤ i.val)
    (ht : tag buf) (tags : Tagged d dst) (ek : k.val = offset)
    {ys : List Cell} {l : ℕ} (done : r = some (ys,l)) :
    ∃ ix' u v out m, LevelRun H d s n k src dst nodes ix buf i w ix' u v out m ks ∧
      u.val = l ∧ Saved d ix dst w ix' out ∧ m.val ≤ 21 ∧ tag v ∧ Tagged d out ∧
      Span d ix' out m w ys := by
  induction sweep generalizing dst ix buf i w k ys l with
  | finish =>
    cases done
    have eq : i = n := span
    subst i
    refine ⟨ix,k,buf,dst,w,?_,ek,(fun _ _ _ e t => ⟨e,t⟩),wi.trans hn,ht,tags,rfl⟩
    cases d
    · apply returns_done h
      simp only [Observed.parent_level_loop_body,lt_self_iff_false,↓reduceIte,returns_pure,and_self]
    · apply returns_done h
      simp only [Observed.parent_pair_level_loop_body,lt_self_iff_false,↓reduceIte,returns_pure,and_self]
  | short => contradiction
  | @step x xs tail off next a b ts res hop _ ih =>
    subst off
    cases res with
    | none => contradiction
    | some q =>
      obtain ⟨zs,t⟩ := q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
      have hw : w.val < 21 := lt_of_le_of_lt wi (lt_of_lt_of_le span.1 hn)
      obtain ⟨j,u,v,eu,tv,wj,sp,more⟩ := trace_hop h (dst := dst) s hop span hn wi ht safe
      obtain ⟨ix',k',v',out,m,run,len,sv,hm,ht',tags',tz⟩ :=
        ih sp wj tv (store_tag tags w hw (H a) (H b)) eu rfl
      refine ⟨_,_,_,_,_,more _ _ _ _ _ _ run,len,retain hw sv,hm,ht',tags',?_⟩
      have lt : w.val < (inc w).val := by rw [inc,next_val _ 21#usize hw]; omega
      have keep := sv w (up H x a b) lt (get_after_put _ _ _ hw) (store_holds tags w hw _ _ _)
      have bound : (inc w).val ≤ m.val := by
        cases zs with
        | nil => rw [show inc w = m from tz]
        | cons z zs => exact Nat.le_of_lt tz.1
      exact ⟨lt_of_lt_of_le lt bound,keep.1,keep.2,tz⟩

#print axioms trace_level
end
end V2.Refine
