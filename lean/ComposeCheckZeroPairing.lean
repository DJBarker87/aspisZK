import ComposeCheckZeroRows

/-! Generic single-endpoint slot arithmetic. Inverses remain symbolic and
no pole, balance, or nonzero-weight premise is needed. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F X Y : Type} [Field F] [DecidableEq Y]

theorem helperTerm_zero_weight (chi value : F) :
    TraceValidityP.helperTermR chi value 0 = 0 := by
  simp only [TraceValidityP.helperTermR,ite_true]

theorem slot_term_sum (xs : List X) (key : X → Y) (hn : (xs.map key).Nodup)
    (value weight : X → F) (q : Y) (chi : F) :
    TraceValidityP.helperTermR chi
      ((xs.map (fun x => if key x = q then value x else 0)).sum)
      ((xs.map (fun x => if key x = q then weight x else 0)).sum) =
      (xs.map (fun x => if key x = q then
        TraceValidityP.helperTermR chi (value x) (weight x) else 0)).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,helperTerm_zero_weight]
  | cons x xs ih =>
    have htail := (List.nodup_cons.mp hn).2
    by_cases hx : key x = q
    · have hoff : ∀ y ∈ xs, key y ≠ q := by
        intro y hy he
        exact (List.nodup_cons.mp hn).1 (List.mem_map.mpr ⟨y,hy,he.trans hx.symm⟩)
      have sz (f : X → F) : (xs.map (fun y => if key y = q then f y else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact if_neg (hoff y hy)
      simp only [List.map_cons,List.sum_cons,hx,ite_true,sz,add_zero]
    · simp only [List.map_cons,List.sum_cons,hx,ite_false,zero_add]
      exact ih htail

theorem sum_slot_terms [Fintype Y] (xs : List X) (key : X → Y)
    (hn : (xs.map key).Nodup) (value weight : X → F) (chi : F) :
    (∑ q, TraceValidityP.helperTermR chi
      ((xs.map (fun x => if key x = q then value x else 0)).sum)
      ((xs.map (fun x => if key x = q then weight x else 0)).sum)) =
      (xs.map (fun x => TraceValidityP.helperTermR chi (value x) (weight x))).sum := by
  simp_rw [slot_term_sum xs key hn value weight]
  have h (ys : List X) :
      (∑ q : Y, (ys.map (fun x => if key x = q then
        TraceValidityP.helperTermR chi (value x) (weight x) else 0)).sum) =
      (ys.map (fun x => TraceValidityP.helperTermR chi (value x) (weight x))).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
      simp
  exact h xs

#print axioms slot_term_sum
#print axioms sum_slot_terms
end PTOP.ComposeCheckZero
end
