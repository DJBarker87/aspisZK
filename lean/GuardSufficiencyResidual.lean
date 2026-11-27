import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A checkable residual criterion, separate from any claim that a runtime
predicate supplies its premises. No finite-field elimination is evaluated. -/
noncomputable section
namespace PTOP.GuardSufficiencyResidual
variable {f Z D Y R S : Type*} [Field f]
  [AddCommGroup Z] [Module f Z] [AddCommGroup D] [Module f D]
  [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]
  [AddCommGroup R] [Module f R] [AddCommGroup S] [Module f S]

/-- Exact missing end-image dimension after honest containment is established. -/
def EndRankResidual (Ed : Z →ₗ[f] D) (Ld : Z →ₗ[f] Y)
    (Vd : Y →ₗ[f] R) (O : Y →ₗ[f] S) : Prop :=
  Module.finrank f ↥(Ed.ker.map Ld) = Module.finrank f ↥(Vd.ker ⊓ O.ker)

/-- Pure subspace core isolated after g02's type-coercion failure. -/
theorem subspace_eq_of_same_dimension (P Q : Submodule f Y)
    (contained : P ≤ Q) (sameDimension : Module.finrank f P = Module.finrank f Q) :
    P = Q := by
  exact Submodule.eq_of_le_of_finrank_le contained (Nat.le_of_eq sameDimension.symm)

theorem coverage_of_rank_residual (Ed : Z →ₗ[f] D) (Ld : Z →ₗ[f] Y)
    (Vd : Y →ₗ[f] R) (O : Y →ₗ[f] S)
    (AddedHonestContainment : Ed.ker.map Ld ≤ Vd.ker ⊓ O.ker)
    (AddedEndRankResidual : EndRankResidual Ed Ld Vd O) :
    Ed.ker.map Ld = Vd.ker ⊓ O.ker := by
  exact subspace_eq_of_same_dimension _ _ AddedHonestContainment AddedEndRankResidual

/-- Absent a nonzero-minor witness or a challenge-law theorem, the only
unconditional finite counting bound on a residual's failure set is total mass. -/
theorem residual_bad_count_le_total {C : Type*} [Fintype C] (bad : Finset C) :
    bad.card ≤ Fintype.card C := Finset.card_le_univ bad

#print axioms subspace_eq_of_same_dimension
#print axioms coverage_of_rank_residual
#print axioms residual_bad_count_le_total
end PTOP.GuardSufficiencyResidual
