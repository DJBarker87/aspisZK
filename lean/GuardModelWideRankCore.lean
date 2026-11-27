import FieldInstance54a
import GuardModelRankInstances

/-! Isolate concrete wide-field rank typeclasses from all model map bodies.
No field enumeration, searched rank or source surjectivity is evaluated. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencyPrefix Module

instance wideOutputFinite : Module.Finite WideE (Output WideE) := output_finite_generic (E:=WideE)
instance wideSourceFinite : Module.Finite WideE (Source WideE) := source_finite_generic (E:=WideE)

theorem wide_output_finrank : finrank WideE (Output WideE) = 196 := output_finrank_generic (E:=WideE)

theorem wide_source_finrank : finrank WideE (Source WideE) = 1024 := source_finrank_generic (E:=WideE)

theorem wide_prefix_range_bound (L : Source WideE →ₗ[WideE] Output WideE) :
    finrank WideE L.range ≤ 196 := prefix_range_bound_generic (E:=WideE) L

#print axioms wide_output_finrank
#print axioms wide_source_finrank
#print axioms wide_prefix_range_bound
end PTOP.GuardModel
