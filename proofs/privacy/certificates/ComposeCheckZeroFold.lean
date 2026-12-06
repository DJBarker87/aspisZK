import ComposeCheckZeroPairing

/-! Symbolic projection of a copy fold. The finite registry is a parameter. -/
noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F X Y : Type} [Field F]

theorem fold_project (xs : List X) (step : Y → X → Y) (proj : Y → F) (delta : X → F)
    (law : ∀ y x, proj (step y x) = proj y + delta x) (initial : Y) :
    proj (xs.foldl step initial) = proj initial + (xs.map delta).sum := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,law,List.map_cons,List.sum_cons,add_assoc]

theorem endpoint_value_projection (values weights : Fin 2 → F) (ep : R0P.CopyEndpoint)
    (tag : Nat) (weight : F) (patterns : Fin 14 → F) (r : Fin 1024) (slot : Fin 2) :
    (R0P.copyAccumulateEndpoint values weights ep tag weight patterns
      (R0P.copySelectors (R0P.rowSel r))).1 slot =
      values slot + if ep.row = r ∧ ep.slot = slot then (tag : F) + patterns ep.pattern else 0 := by
  simp only [R0P.copyAccumulateEndpoint,selector_at,R0P.rowSel,Function.update_apply]
  by_cases hs : slot = ep.slot
  · subst slot
    by_cases hr : ep.row = r <;> simp [hr]
  · simp [hs,Ne.symm hs]

theorem endpoint_weight_projection (values weights : Fin 2 → F) (ep : R0P.CopyEndpoint)
    (tag : Nat) (weight : F) (patterns : Fin 14 → F) (r : Fin 1024) (slot : Fin 2) :
    (R0P.copyAccumulateEndpoint values weights ep tag weight patterns
      (R0P.copySelectors (R0P.rowSel r))).2 slot =
      weights slot + if ep.row = r ∧ ep.slot = slot then weight else 0 := by
  simp only [R0P.copyAccumulateEndpoint,selector_at,R0P.rowSel,Function.update_apply]
  by_cases hs : slot = ep.slot
  · subst slot
    by_cases hr : ep.row = r <;> simp [hr]
  · simp [hs,Ne.symm hs]

#print axioms fold_project
#print axioms endpoint_value_projection
#print axioms endpoint_weight_projection
end PTOP.ComposeCheckZero
end
