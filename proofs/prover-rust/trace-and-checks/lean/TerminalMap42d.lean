import TerminalMap42b
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable (H : Polynomial QM31Exact →+* Polynomial QM31Exact)
variable (hC : ∀ a, H (C a) = C a)
include hC

def copyMap42 (state : CopyPolyState) : CopyPolyState :=
  ⟨fun i => H (state.pv i), fun i => H (state.pw i), fun i => H (state.cv i), fun i => H (state.cw i)⟩

theorem copyStepPolynomial_map42 (high low pattern : Nat → Polynomial QM31Exact) (link : CopyLink)
    (weight : QM31Exact) (state : CopyPolyState) :
    copyMap42 H (copyStepPolynomial high low pattern link weight state) =
    copyStepPolynomial (fun i => H (high i)) (fun i => H (low i)) (fun i => H (pattern i)) link weight (copyMap42 H state) := by
  simp only [copyMap42, copyStepPolynomial]
  congr 1 <;> funext j <;> split_ifs <;>
    simp only [endpointValuePolynomial_map42 H hC, endpointWeightPolynomial_map42 H hC,
      rowSelectorPolynomial_map42 H hC, map_zero]

theorem copyFoldPolynomial_map42 (high low pattern : Nat → Polynomial QM31Exact)
    (append : U64) (variant : CopyVariant) (k : Nat) :
    copyMap42 H (copyFoldPolynomial high low pattern append variant k) =
    copyFoldPolynomial (fun i => H (high i)) (fun i => H (low i)) (fun i => H (pattern i)) append variant k := by
  induction k with
  | zero => simp only [copyFoldPolynomial_zero, copyMap42, zeroCopyPolyState, map_zero]
  | succ k ih => rw [copyFoldPolynomial_succ, copyFoldPolynomial_succ, copyStepPolynomial_map42 H hC, ih]

theorem copyPolyRow_map42 (state : CopyPolyState) (s : Fin 4) (i : Fin 2) :
    H (copyPolyRow state s i) = copyPolyRow (copyMap42 H state) s i := by
  fin_cases s <;> rfl

theorem copyResidualPolynomial_map42 (chi : QM31Exact) (helper : Polynomial QM31Exact)
    (row : Fin 4 → Fin 2 → Polynomial QM31Exact) :
    H (copyResidualPolynomial chi helper row) =
    copyResidualPolynomial chi (H helper) (fun s i => H (row s i)) := by
  simp only [copyResidualPolynomial, copyResidualFormula, map_sub, map_mul, map_add, hC]

#print axioms copyStepPolynomial_map42
#print axioms copyFoldPolynomial_map42
#print axioms copyPolyRow_map42
#print axioms copyResidualPolynomial_map42
end I3
