import ComposeCheckZeroCore

/-! Sparse descriptor selection, before evaluating any field recurrence. -/
noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F : Type} [Field F]

theorem selector_at (b r : Fin 1024) :
    R0P.copySelectorRow (R0P.copySelectors (R0P.rowSel (K := F) b)) r = R0P.rowSel b r := by
  simp only [R0P.copySelectorRow, R0P.copySelectors, R0P.g2_high_row, R0P.g2_low_row, R0P.rowSel]
  by_cases hr : r = b
  · subst r
    simp
  · have hpair : ¬ (r.val / 16 = b.val / 16 ∧ r.val % 16 = b.val % 16) := by
      intro h
      apply hr
      apply Fin.ext
      omega
    by_cases hh : r.val / 16 = b.val / 16
    · have hl : r.val % 16 ≠ b.val % 16 := fun h => hpair ⟨hh,h⟩
      simp only [if_pos hh, if_neg hl, if_neg hr, mul_zero]
    · simp only [if_neg hh, if_neg hr, zero_mul]

theorem endpoint_inactive (values weights : Fin 2 → F) (endpoint : R0P.CopyEndpoint)
    (tag : Nat) (weight : F) (patterns : Fin 14 → F) (selectors : R0P.CopySelectors F)
    (zero_selector : R0P.copySelectorRow selectors endpoint.row = 0) :
    R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns selectors = (values, weights) := by
  simp only [R0P.copyAccumulateEndpoint, zero_selector, zero_mul, add_zero]
  apply Prod.ext
  · funext i
    by_cases h : i = endpoint.slot <;> simp [h]
  · funext i
    by_cases h : i = endpoint.slot <;> simp [h]

theorem step_inactive (pub : R0P.Public F) (patterns : Fin 14 → F) (r : Fin 1024)
    (row : R0P.CopyRowExtension F) (link : R0P.CopyLink)
    (producer_off : link.producer.row ≠ r) (consumer_off : link.consumer.row ≠ r) :
    R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)) row link = row := by
  have hp : R0P.copySelectorRow (R0P.copySelectors (R0P.rowSel (K := F) r)) link.producer.row = 0 := by
    rw [selector_at]
    exact if_neg producer_off
  have hc : R0P.copySelectorRow (R0P.copySelectors (R0P.rowSel (K := F) r)) link.consumer.row = 0 := by
    rw [selector_at]
    exact if_neg consumer_off
  unfold R0P.copyAccumulateRow
  dsimp only
  rw [endpoint_inactive _ _ _ _ _ _ _ hp, endpoint_inactive _ _ _ _ _ _ _ hc]

/-- A generic fold discards every step known to be the identity. -/
theorem fold_filter_identity {A B : Type} (step : B → A → B) (keep : A → Bool)
    (skip : ∀ a, keep a = false → ∀ b, step b a = b) (xs : List A) (initial : B) :
    xs.foldl step initial = (xs.filter keep).foldl step initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons a xs ih =>
    cases hk : keep a
    · simp only [List.foldl_cons, List.filter_cons, hk, Bool.false_eq_true, ite_false]
      rw [skip a hk initial]
      exact ih initial
    · simp only [List.foldl_cons, List.filter_cons, hk, ite_true]
      exact ih (step initial a)

/-- The full literal fold may be filtered to a single physical row BEFORE
any pattern or field value is evaluated. -/
theorem copy_fold_sparse (pub : R0P.Public F) (patterns : Fin 14 → F) (r : Fin 1024)
    (initial : R0P.CopyRowExtension F) :
    R0P.copyLinks.foldl (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r))) initial =
      (R0P.copyLinks.filter (fun link => decide (link.producer.row = r ∨ link.consumer.row = r))).foldl
        (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r))) initial := by
  apply fold_filter_identity
  intro link hk row
  have hn : ¬ (link.producer.row = r ∨ link.consumer.row = r) := of_decide_eq_false hk
  exact step_inactive pub patterns r row link (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))

/-- Only a 136-descriptor Bool filter is reduced here; no field, inverse,
1024-cell sum, or accumulated recurrence is evaluated. -/
theorem row11_descriptor :
    R0P.copyLinks.filter (fun link => decide (link.producer.row = 11 ∨ link.consumer.row = 11)) =
      [⟨1124073479, 0, 0, ⟨11, 0, 1⟩, ⟨28, 0, 1⟩⟩] := by
  rfl

#print axioms selector_at
#print axioms endpoint_inactive
#print axioms step_inactive
#print axioms fold_filter_identity
#print axioms copy_fold_sparse
#print axioms row11_descriptor
end PTOP.ComposeCheckZero
end
