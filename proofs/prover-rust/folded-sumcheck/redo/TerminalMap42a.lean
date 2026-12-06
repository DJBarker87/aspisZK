import I3CompleteTerminalReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- Constantization retains exactly evaluation at z, as a polynomial. -/
def freeze42 (z : QM31Exact) : Polynomial QM31Exact →+* Polynomial QM31Exact :=
  Polynomial.C.comp (Polynomial.evalRingHom z)

@[simp] theorem freeze_C42 (z a : QM31Exact) : freeze42 z (C a) = C a := by
  simp [freeze42]

/- Abstract component transport; H fixes the coefficient field. -/
section Map
variable (H : Polynomial QM31Exact →+* Polynomial QM31Exact)
variable (hC : ∀ a, H (C a) = C a)
include hC

theorem terminalPartsPolynomial_map42 (mu : QM31Exact) (eq comp h1 active : Polynomial QM31Exact) :
    H (terminalPartsPolynomial mu eq comp h1 active) =
      terminalPartsPolynomial mu (H eq) (H comp) (H h1) (H active) := by
  simp only [terminalPartsPolynomial, map_add, map_mul, map_sub, map_one, map_ofNat, hC]

theorem equalityPolynomial_map42 (left : Fin 10 → QM31Exact) (p : Fin 10 → Polynomial QM31Exact) :
    H (equalityPolynomial left p) = equalityPolynomial left (fun i => H (p i)) := by
  simp only [equalityPolynomial, equalityCell, map_prod, map_add, map_sub, map_mul, map_one, map_ofNat, hC]

theorem selectorTree_map42 (p : Nat → Polynomial QM31Exact) (k r : Nat) :
    H (selectorTree p k r) = selectorTree (fun i => H (p i)) k r := by
  induction k generalizing r with
  | zero => simp only [selectorTree]; split_ifs <;> simp only [map_one, map_zero]
  | succ k ih =>
    simp only [selectorTree]
    split_ifs <;> simp only [map_mul, ih, map_sub, map_one]

end Map
#print axioms terminalPartsPolynomial_map42
#print axioms equalityPolynomial_map42
#print axioms selectorTree_map42
end I3
