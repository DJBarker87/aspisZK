import FreshLeaves
import DuplicateLeaves
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

theorem append_span {d : Bool} {ix : Keys} {src : Bank} {n i : Usize} {xs : List Cell}
    (tags : Tagged d src) (h : Span d ix src n i xs) (hn : n.val < 21)
    (k : U32) (a b : Block) :
    Span d (put ix n k) (storeNode d src n a b) (inc n) i
      (xs ++ [⟨k,value a,value b⟩]) := by
  have nxt := opening_inc n hn
  induction xs generalizing i with
  | nil =>
    have e : i = n := h
    subst i
    exact ⟨show n.val < (inc n).val by omega,get_after_put _ _ _ hn,
      store_holds tags n hn k a b,rfl⟩
  | cons x xs ih =>
    obtain ⟨lt,eq,⟨fst,snd⟩,tail⟩ := h
    change i.val < n.val at lt
    refine ⟨show i.val < (inc n).val by omega,(untouched _ _ _ _ lt.ne').trans eq,
      ⟨?_,?_⟩,ih tail⟩
    · simp only [storeNode,untouched _ _ _ _ lt.ne',fst]
    · intro hd
      simp only [storeNode,ite_eq_left hd,untouched _ _ _ _ lt.ne',snd hd]

theorem last_span {d : Bool} {ix : Keys} {src : Bank} {n i : Usize} {xs : List Cell}
    (h : Span d ix src n i xs) (lt : i.val < n.val) :
    ∃ c ∈ xs, get21 ix (predIx n) = c.key ∧ Holds d src (predIx n) c := by
  induction xs generalizing i with
  | nil =>
    have e : i = n := h
    subst i; omega
  | cons x xs ih =>
    obtain ⟨hi,eq,holds,tail⟩ := h
    by_cases e : i.val+1 = n.val
    · have back : predIx n = i := UScalar.val_eq_imp _ _ (by rw [pred_val n (by omega)]; omega)
      exact ⟨x,by simp,by rw [back]; exact ⟨eq,holds⟩⟩
    obtain ⟨c,mem,r⟩ := ih tail (by rw [inc,next_val _ _ hi]; omega)
    exact ⟨c,List.mem_cons_of_mem _ mem,r⟩

#print axioms append_span
#print axioms last_span
end
end V2.Refine
