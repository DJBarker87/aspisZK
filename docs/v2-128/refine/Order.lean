import Routes
import PaddingPair
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

abbrev predIx (j : Usize) := Usize.wrapping_sub j 1#usize

theorem pred_val (j : Usize) (hj : 0 < j.val) : (predIx j).val = j.val - 1 := by
  have b := j.hBounds
  rw [predIx,Usize.wrapping_sub_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq]
  rw [show j.val + (2^UScalarTy.Usize.numBits - 1) = (j.val-1) + 2^UScalarTy.Usize.numBits by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def Increasing (ix : Keys) (n i : Usize) :=
  ∀ j : Usize, i.val ≤ j.val → j < n → (get21 ix (predIx j)).val < (get21 ix j).val

theorem order_loop (ix : Keys) (n i : Usize) (hi : 0 < i.val) (hn : n.val ≤ 21) :
    ∃ j, strict_order_loop ix n i = Result.ok j ∧ (¬j < n ↔ Increasing ix n i) := by
  generalize hf : n.val - i.val = fuel
  induction fuel generalizing i with
  | zero =>
    have h : ¬ i < n := Nat.not_lt.mpr (by omega)
    refine ⟨i,?_,iff_of_true h (fun j hj lt => ?_)⟩
    · unfold strict_order_loop
      rw [loop]
      simp only [strict_order_loop.body,h,↓reduceIte,bind_ok]
    · change j.val < n.val at lt
      omega
  | succ fuel ih =>
    have h : i < n := by change i.val < n.val; omega
    have le : i.val < 21 := lt_of_lt_of_le h hn
    have p : (predIx i).val < 21 := by rw [pred_val i hi]; omega
    have next : (inc i).val = i.val+1 := next_val i n h
    have cur := get_ok ix i le
    have prev := get_ok ix (predIx i) p
    by_cases bad : get21 ix (predIx i) ≥ get21 ix i
    · refine ⟨i,?_,iff_of_false (not_not.mpr h) (fun k => (not_lt.mpr bad) (k i le_rfl h))⟩
      unfold strict_order_loop
      unfold predIx at *
      rw [loop]
      simp only [strict_order_loop.body,h,↓reduceIte,bind_lift,prev,cur,bind_ok,bad]
    obtain ⟨j,e,r⟩ := ih (inc i) (by omega) (by omega)
    refine ⟨j,?_,r.trans ⟨?_,?_⟩⟩
    · unfold strict_order_loop at e ⊢
      unfold predIx at *
      rw [loop,strict_order_loop.body]
      simp only [h,↓reduceIte,bind_lift,prev,cur,bind_ok,bad]
      exact e
    · intro k u le lt
      by_cases eq : i.val = u.val
      · rw [← UScalar.val_eq_imp _ _ eq]
        exact lt_of_not_ge bad
      exact k u (by omega) lt
    · exact fun k u le => k u (by omega)

open scoped Classical in
theorem order_test (ix : Keys) (n : Usize) (hn : n.val ≤ 21) :
    strict_order ix n = Result.ok (paddingVerdict (Increasing ix n 1#usize)) := by
  obtain ⟨j,e,r⟩ := order_loop ix n 1#usize (by simp) hn
  rw [strict_order,e,bind_ok,paddingVerdict,← r]
  split <;> simp_all only [not_true_eq_false]

theorem span_key {d : Bool} {ix : Keys} {src : Bank} {n i : Usize} {xs : List Cell}
    (h : Span d ix src n i xs) (j : Usize) (le : i.val ≤ j.val) (lt : j < n) :
    ∃ x ∈ xs, get21 ix j = x.key := by
  induction xs generalizing i with
  | nil => exact (Nat.not_le.mpr (show j.val < n.val from lt) ((show i = n from h) ▸ le)).elim
  | cons x xs ih =>
    by_cases eq : i.val = j.val
    · exact ⟨x,by simp,by rw [← UScalar.val_eq_imp _ _ eq,h.2.1]⟩
    obtain ⟨y,hy,e⟩ := ih h.2.2.2 (by rw [inc,next_val i n h.1]; omega)
    exact ⟨y,List.mem_cons_of_mem _ hy,e⟩

theorem span_lt {d : Bool} {ix : Keys} {src : Bank} {n i : Usize} {xs : List Cell}
    (h : Span d ix src n i xs) (ord : Sorted xs) (j k : Usize)
    (le : i.val ≤ j.val) (lt : j.val < k.val) (kn : k < n) :
    (get21 ix j).val < (get21 ix k).val := by
  induction xs generalizing i with
  | nil =>
    have e : i = n := h
    subst i
    change k.val < n.val at kn
    omega
  | cons x xs ih =>
    have e : (inc i).val = i.val+1 := next_val i n h.1
    obtain ⟨u,v⟩ := List.pairwise_cons.mp ord
    by_cases eq : i.val = j.val
    · obtain ⟨y,hy,f⟩ := span_key h.2.2.2 k (by omega) kn
      rw [← UScalar.val_eq_imp _ _ eq,h.2.1,f]
      exact u y hy
    exact ih h.2.2.2 v (by omega)

#print axioms pred_val
#print axioms order_loop
#print axioms order_test
#print axioms span_key
#print axioms span_lt
end
end V2.Refine
