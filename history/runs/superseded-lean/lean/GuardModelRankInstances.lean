import GuardSufficiencyPrefix
import Mathlib.Algebra.Field.ZMod

/-! Synthesize finite-product instances at an abstract scalar field, before
specializing to the nested quadratic WideE representation. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.GuardSufficiencyPrefix Module
variable {E : Type*} [Field E]

theorem output_finite_generic : Module.Finite E (Output E) := inferInstance
theorem source_finite_generic : Module.Finite E (Source E) := inferInstance

theorem output_finrank_generic : finrank E (Output E) = 196 := by
  simp [Output,B,finrank_pi_fintype]

theorem source_finrank_generic : finrank E (Source E) = 1024 := by
  simp [Source,Four,B,finrank_pi_fintype]

theorem prefix_range_bound_generic (L : Source E →ₗ[E] Output E) :
    finrank E L.range ≤ 196 := by
  have h := Submodule.finrank_le L.range
  rwa [output_finrank_generic] at h

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem smallest_output_finrank : finrank (ZMod 3) (Output (ZMod 3)) = 196 :=
  output_finrank_generic (E:=ZMod 3)

#print axioms output_finite_generic
#print axioms source_finite_generic
#print axioms prefix_range_bound_generic
#print axioms smallest_output_finrank
end PTOP.GuardModel
