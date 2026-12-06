import I3ConstantColumnsPolynomial
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option linter.unusedSimpArgs false

theorem external_initial_canonical : ∀ row ∈ aspis_statement.poseidon2.EXTERNAL_INITIAL.val,
    ∀ q ∈ row.val, CanonM31 q := by
  simp [aspis_statement.poseidon2.EXTERNAL_INITIAL,Array.make_val,CanonM31,AspisV8R15.ExactTowerBase.P]

theorem external_final_canonical : ∀ row ∈ aspis_statement.poseidon2.EXTERNAL_FINAL.val,
    ∀ q ∈ row.val, CanonM31 q := by
  simp [aspis_statement.poseidon2.EXTERNAL_FINAL,Array.make_val,CanonM31,AspisV8R15.ExactTowerBase.P]

#print axioms external_initial_canonical
#print axioms external_final_canonical
end I3
