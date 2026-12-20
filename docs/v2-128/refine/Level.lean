import Iteration
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def Saved (d : Bool) (ix : Keys) (dst : Bank) (w : Usize) (ix' : Keys) (out : Bank) :=
  ∀ (j : Usize) (x : Cell), j.val < w.val → get21 ix j = x.key → Holds d dst j x →
    get21 ix' j = x.key ∧ Holds d out j x

def Complete (d : Bool) (nodes : Slots) (w : Usize) (ix : Keys) (k : Usize)
    (buf : PrefixedNode) (dst : Bank) (m : Usize) (ys : List Cell) :=
  m.val ≤ 21 ∧ k.val ≤ nodes.1.val.length ∧ tag buf ∧ Tagged d dst ∧ Span d ix dst m w ys

theorem retain {d : Bool} {ix ix' : Keys} {dst out : Bank} {w : Usize} {p : U32} {a b : Block}
    (hw : w.val < 21)
    (h : Saved d (put ix w p) (storeNode d dst w a b) (inc w) ix' out) :
    Saved d ix dst w ix' out := by
  intro j x lt e t
  apply h j x (by rw [inc,next_val _ 21#usize hw]; omega)
  · rw [untouched _ _ _ _ lt.ne',e]
  simp only [Holds,storeNode,untouched _ _ _ _ lt.ne']
  exact ⟨t.1,fun hd => by rw [ite_eq_left hd,untouched _ _ _ _ lt.ne']; exact t.2 hd⟩

theorem sweep_loop (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (xs : List Cell) (span : Span d ix src n i xs) (ord : Sorted xs)
    (hn : n.val ≤ 21) (wi : w.val ≤ i.val) (ht : tag buf) (tags : Tagged d dst)
    (safe : Safe nodes) (hk : k.val ≤ nodes.1.val.length) :
    ∃ ix' l v out j m ks r, drive d s n k src dst nodes ix buf i w = Result.ok (ix',l,v,out,j,m) ∧
      Sweep H d nodes xs k.val ks r ∧
      match r with
      | none => j ≠ n
      | some (ys,u) => j = n ∧ u = l.val ∧ Saved d ix dst w ix' out ∧
          Complete d nodes w ix' l v out m ys := by
  generalize hf : xs.length = fuel
  induction fuel using Nat.strong_induction_on generalizing ix dst i w buf k xs with
  | h fuel ih =>
    cases xs with
    | nil =>
      have e : i = n := span
      subst i
      exact ⟨_,_,_,_,_,_,_,_,drive_end d s n k src dst nodes ix buf w,.finish,
        rfl,rfl,(fun _ _ _ e t => ⟨e,t⟩),wi.trans hn,hk,ht,tags,rfl⟩
    | cons x xs =>
      have hi : i < n := span.1
      have hw : w.val < 21 := lt_of_le_of_lt wi (lt_of_lt_of_le hi hn)
      rcases iteration H hash d s n k src dst nodes ix buf i w x xs span hn wi ht safe hk with
        ⟨alone,short,out,run⟩ | ⟨ys,l,a,b,j,v,hop,tv,wj,hl,sp,run⟩
      · exact ⟨_,_,_,_,_,_,_,_,run,.short alone short,ne_of_lt hi⟩
      obtain ⟨sorted,_,len⟩ := hop_order hop ord
      have less : ys.length < fuel := by rw [← hf,List.length_cons]; omega
      obtain ⟨ix',k',v',out,j',m,ks,r,eq,h,post⟩ :=
        ih ys.length less l _ _ v j (inc w) ys sp sorted wj tv (store_tag tags w hw _ _) hl rfl
      refine ⟨_,_,_,_,_,_,_,_,run.trans eq,.step hop h,?_⟩
      cases r with
      | none => exact post
      | some q =>
        obtain ⟨zs,u⟩ := q
        obtain ⟨jn,ul,sv,hm,hk',ht',tags',tz⟩ := post
        have lt : w.val < (inc w).val := by rw [inc,next_val _ 21#usize hw]; omega
        have keep := sv w (up H x a b) lt (get_after_put _ _ _ hw) (store_holds tags w hw _ _ _)
        have bound : (inc w).val ≤ m.val := by
          cases zs with
          | nil => rw [show inc w = m from tz]
          | cons z zs => exact Nat.le_of_lt tz.1
        exact ⟨jn,ul,retain hw sv,hm,hk',ht',tags',lt_of_lt_of_le lt bound,keep.1,keep.2,tz⟩

#print axioms retain
#print axioms sweep_loop
end
end V2.Refine
