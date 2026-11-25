import I3PatternPolynomial
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem copy_pattern_offsets_canonical :
    ∀ pattern ∈ aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_PATTERNS.val,
      ∀ q ∈ pattern.offsets.val, CanonM31 q := by
  simp [aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_PATTERNS,
    aspis_statement.pool_v1.pair_forest_copy_terminal.constants.PATTERN_U32_ALL_ZERO,
    Array.make_val,Array.repeat_val,CanonM31,AspisV8R15.ExactTowerBase.P]

#print axioms copy_pattern_offsets_canonical
end I3
