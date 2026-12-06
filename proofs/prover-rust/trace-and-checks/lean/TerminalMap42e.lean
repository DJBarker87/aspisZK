import TerminalMap42b
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable (H : Polynomial QM31Exact →+* Polynomial QM31Exact)
variable (hC : ∀ a, H (C a) = C a)
include hC

theorem externalMatrixRow_map42 (output : Nat) (a b c d : Polynomial QM31Exact) :
    H (externalMatrixRow output a b c d) = externalMatrixRow output (H a) (H b) (H c) (H d) := by
  unfold externalMatrixRow
  split <;> simp only [map_add, map_mul, map_ofNat]

theorem matrixGroups_map42 (p : Nat → Polynomial QM31Exact) (n j : Nat) :
    H (matrixGroups p n j) = matrixGroups (fun i => H (p i)) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [matrixGroups, matrixGroup]
    split_ifs <;> simp only [externalMatrixRow_map42 H hC, ih]

theorem poseidonExternal_map42 (p : Nat → Polynomial QM31Exact) (j : Nat) :
    H (poseidonExternal p j) = poseidonExternal (fun i => H (p i)) j := by
  simp only [poseidonExternal, poseidonMix, map_add, matrixGroups_map42 H hC]

theorem internalLinear_map42 (p : Nat → Polynomial QM31Exact) (j : Nat) :
    H (internalLinear p j) = internalLinear (fun i => H (p i)) j := by
  simp only [internalLinear, internalTail]
  split_ifs <;> simp only [map_add, map_sub, map_sum, map_mul, map_natCast]

#print axioms externalMatrixRow_map42
#print axioms matrixGroups_map42
#print axioms poseidonExternal_map42
#print axioms internalLinear_map42
end I3
