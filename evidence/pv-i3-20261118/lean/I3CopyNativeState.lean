import I3CopyStatePolynomial
import I3ArrayDefault
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
abbrev TwoQ := Array aspis_core.field.QM31 2#usize
abbrev CopyNativeState := TwoQ × TwoQ × TwoQ × TwoQ

def CopyNativeCanonical (state : CopyNativeState) : Prop :=
  (∀ q ∈ state.1.val, CanonQM31 q) ∧ (∀ q ∈ state.2.1.val, CanonQM31 q) ∧
  (∀ q ∈ state.2.2.1.val, CanonQM31 q) ∧ (∀ q ∈ state.2.2.2.val, CanonQM31 q)

def CopyNativeReads (actual : CopyNativeState) (model : CopyPolyState) (x : QM31Exact) : Prop :=
  (∀ j, (model.pv j).eval x=absQM31 actual.1[j]!) ∧
  (∀ j, (model.pw j).eval x=absQM31 actual.2.1[j]!) ∧
  (∀ j, (model.cv j).eval x=absQM31 actual.2.2.1[j]!) ∧
  (∀ j, (model.cw j).eval x=absQM31 actual.2.2.2[j]!)

theorem zero_two_array_decode (j : Nat) : absQM31 (Array.repeat 2#usize aspis_core.field.QM31.ZERO)[j]! =0 := by
  by_cases hj : j<2
  · simp only [Array.getElem!_Nat_eq,Array.repeat_val,show (2#usize).val=2 from rfl,List.getElem!_replicate,hj,↓reduceIte,absQM31_zero]
  · rw [array_default_ge _ j (by change 2≤j; omega),absQM31_default]

#print axioms zero_two_array_decode
end I3
