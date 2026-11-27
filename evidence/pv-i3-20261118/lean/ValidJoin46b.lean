import ValidJoin46a

noncomputable section
namespace I3
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- Boolean selector readback, without unfolding any accumulated copy fold. -/
theorem copy_selector_row46 {F : Type} [Field F] (b r : Fin 1024) :
    R0P.copySelectorRow (R0P.copySelectors (R0P.rowSel (K := F) b)) r =
      if r = b then 1 else 0 := by
  simp only [R0P.copySelectorRow, R0P.copySelectors, R0P.g2_high_row,
    R0P.g2_low_row, R0P.rowSel]
  by_cases hr : r = b
  · subst r; simp
  · have hn : ¬ (r.val / 16 = b.val / 16 ∧ r.val % 16 = b.val % 16) := by
      intro h
      apply hr
      apply Fin.ext
      omega
    simp only [hr, if_false]
    by_cases hhi : r.val / 16 = b.val / 16 <;>
      by_cases hlo : r.val % 16 = b.val % 16 <;> simp_all

/-- An endpoint outside this Boolean row leaves both arrays unchanged. -/
theorem endpoint_miss46 {F : Type} [Field F] (b : Fin 1024)
    (values weights : Fin 2 → F) (endpoint : R0P.CopyEndpoint)
    (tag : Nat) (weight : F) (patterns : Fin 14 → F)
    (miss : endpoint.row ≠ b) :
    R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns
      (R0P.copySelectors (R0P.rowSel b)) = (values, weights) := by
  simp only [R0P.copyAccumulateEndpoint, copy_selector_row46, if_neg miss,
    zero_mul, add_zero, Function.update_eq_self]

/-- Generic filter identity: the full table is never normalized as a fold. -/
theorem fold_filter_identity46 {α β : Type} (step : β → α → β) (keep : α → Bool)
    (miss : ∀ a, keep a = false → ∀ st, step st a = st)
    (xs : List α) (st : β) :
    xs.foldl step st = (xs.filter keep).foldl step st := by
  induction xs generalizing st with
  | nil => rfl
  | cons a xs ih =>
    cases ha : keep a with
    | false => simp only [List.foldl_cons, List.filter_cons, ha, Bool.false_eq_true,
        ↓reduceIte, miss a ha]; exact ih st
    | true => simp only [List.foldl_cons, List.filter_cons, ha, ↓reduceIte]; exact ih _

#print axioms copy_selector_row46
#print axioms endpoint_miss46
#print axioms fold_filter_identity46
end I3
