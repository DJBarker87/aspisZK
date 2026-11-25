import ValidJoin49b
noncomputable section
namespace I3
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem row_ext49 {F : Type} (a b : R0P.CopyRowExtension F)
    (hp : a.producerValues = b.producerValues) (hw : a.producerWeights = b.producerWeights)
    (hc : a.consumerValues = b.consumerValues) (hd : a.consumerWeights = b.consumerWeights) : a = b := by
  cases a
  cases b
  cases hp
  cases hw
  cases hc
  cases hd
  rfl

/-- One model endpoint contributes only at its physical row and slot. -/
theorem endpoint_values49 {F : Type} [Field F] (b : Fin 1024)
    (values weights : Fin 2 → F) (endpoint : R0P.CopyEndpoint)
    (tag : Nat) (weight : F) (patterns : Fin 14 → F) (i : Fin 2) :
    (R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns
      (R0P.copySelectors (R0P.rowSel b))).1 i =
      values i + if endpoint.row = b ∧ endpoint.slot = i then (tag : F) + patterns endpoint.pattern else 0 := by
  simp only [R0P.copyAccumulateEndpoint, copy_selector_row46, Function.update_apply]
  by_cases hs : i = endpoint.slot <;> by_cases hr : endpoint.row = b <;> simp_all [eq_comm]

theorem endpoint_weights49 {F : Type} [Field F] (b : Fin 1024)
    (values weights : Fin 2 → F) (endpoint : R0P.CopyEndpoint)
    (tag : Nat) (weight : F) (patterns : Fin 14 → F) (i : Fin 2) :
    (R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns
      (R0P.copySelectors (R0P.rowSel b))).2 i =
      weights i + if endpoint.row = b ∧ endpoint.slot = i then weight else 0 := by
  simp only [R0P.copyAccumulateEndpoint, copy_selector_row46, Function.update_apply]
  by_cases hs : i = endpoint.slot <;> by_cases hr : endpoint.row = b <;> simp_all [eq_comm]

#print axioms row_ext49
#print axioms endpoint_values49
#print axioms endpoint_weights49
end I3
