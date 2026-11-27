import AspisWeightsScalarRefine
import AspisWeightsPermDot

set_option autoImplicit false
attribute [local irreducible] AspisR1.RoundPairing.quarter
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation
open scoped BigOperators
noncomputable section

/-- The source table has the model dual-fold exponent order. -/
theorem weights_perm_index (j : Fin 4) :
    (arrayAt weights.PERM j).val = (4-j.val)%4 := by
  fin_cases j <;> simp [arrayAt,weights.PERM]

def weightsScalarValue (f : Array aspis_core.field.QM31 4#usize)
    (p : Array aspis_core.field.wide_exact.WideExact 4#usize) : WideExact :=
  AspisR1.RoundPairing.quarter * ∑ a : Fin 4,
    absE (weightsPermWide p a) * algebraMap QM31Exact WideExact (absQM31 (arrayAt f a))

/-- Array-form scalar_factor; no factor or powers correspondence is assumed. -/
theorem weights_scalar_array_refines
    (f : Array aspis_core.field.QM31 4#usize)
    (p : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (hp : ∀ a, CanonE (arrayAt p a)) :
    ∃ z, weights.Weights.scalar_factor f p = .ok z ∧ CanonE z ∧
      absE z = weightsScalarValue f p := by
  obtain ⟨f0,f1,f2,f3,rfl⟩ := weights_array_four f
  obtain ⟨p0,p1,p2,p3,rfl⟩ := weights_array_four p
  have cp : ∀ x ∈ [p0,p1,p2,p3], CanonE x := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hp ⟨0,by scalar_tac⟩
    · exact hp ⟨1,by scalar_tac⟩
    · exact hp ⟨2,by scalar_tac⟩
    · exact hp ⟨3,by scalar_tac⟩
  obtain ⟨z,hz,cz,ez⟩ := weights_scalar_factor_refines f0 f1 f2 f3 p0 p1 p2 p3 cp
  refine ⟨z,hz,cz,?_⟩
  rw [ez]
  simp only [weightsScalarValue,Fin.sum_univ_four]
  simp [weightsPermWide,weights.PERM,arrayAt]
  <;> ring

/-- Instantiating a proved powers array gives the scalarFactor in the existing model. -/
theorem weights_scalar_value_powers
    (f : Array aspis_core.field.QM31 4#usize)
    (p : Array aspis_core.field.wide_exact.WideExact 4#usize) (a : WideExact)
    (hp : ∀ j : Fin 4, absE (arrayAt p j) = a ^ j.val) :
    weightsScalarValue f p = AspisWeightsFactors.scalarFactor a
      (fun j => algebraMap QM31Exact WideExact (absQM31 (arrayAt f j))) := by
  unfold weightsScalarValue AspisWeightsFactors.scalarFactor
  apply congrArg (fun x : WideExact => AspisR1.RoundPairing.quarter*x)
  apply Finset.sum_congr rfl
  intro j _
  unfold weightsPermWide
  rw [hp]
  change a ^ (arrayAt weights.PERM j).val * _ = _
  rw [weights_perm_index]
  exact mul_comm _ _

#print axioms weights_perm_index
#print axioms weights_scalar_array_refines
#print axioms weights_scalar_value_powers
end
end AspisRefine
