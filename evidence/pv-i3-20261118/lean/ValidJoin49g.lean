import ValidJoin49d
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- One polynomial endpoint value, with its selector and slot equations
explicitly named as ADDED local transport premises. -/
theorem endpoint_value_eval49 (old : Nat → Polynomial QM31Exact)
    (selector pattern : Polynomial QM31Exact) (tag x : QM31Exact)
    (slot : Nat) (endpoint : R0P.CopyEndpoint) (b : Fin 1024) (i : Fin 2)
    (added_slot49 : slot = endpoint.slot.val)
    (added_selector49 : selector.eval x = if endpoint.row = b then 1 else 0) :
    (endpointValuePolynomial old selector pattern tag slot i.val).eval x =
      (old i.val).eval x +
        if endpoint.row = b ∧ endpoint.slot = i then tag + pattern.eval x else 0 := by
  have hs : i.val = slot ↔ endpoint.slot = i := by
    rw [added_slot49]
    exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
  unfold endpointValuePolynomial
  by_cases hslot : i.val = slot
  · rw [if_pos hslot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, added_selector49]
    by_cases hr : endpoint.row = b <;> simp [hr, hs.mp hslot]
  · rw [if_neg hslot]
    have hn : endpoint.slot ≠ i := fun h => hslot (hs.mpr h)
    simp [hn]

theorem endpoint_weight_eval49 (old : Nat → Polynomial QM31Exact)
    (selector : Polynomial QM31Exact) (weight x : QM31Exact)
    (slot : Nat) (endpoint : R0P.CopyEndpoint) (b : Fin 1024) (i : Fin 2)
    (added_slot49 : slot = endpoint.slot.val)
    (added_selector49 : selector.eval x = if endpoint.row = b then 1 else 0) :
    (endpointWeightPolynomial old selector weight slot i.val).eval x =
      (old i.val).eval x + if endpoint.row = b ∧ endpoint.slot = i then weight else 0 := by
  have hs : i.val = slot ↔ endpoint.slot = i := by
    rw [added_slot49]
    exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
  unfold endpointWeightPolynomial
  by_cases hslot : i.val = slot
  · rw [if_pos hslot, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, added_selector49]
    by_cases hr : endpoint.row = b <;> simp [hr, hs.mp hslot]
  · rw [if_neg hslot]
    have hn : endpoint.slot ≠ i := fun h => hslot (hs.mpr h)
    simp [hn]

#print axioms endpoint_value_eval49
#print axioms endpoint_weight_eval49
end I3
