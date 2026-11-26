import GuardSufficiencyPhysicalLower
import GuardSufficiencyCompensation

/-! A smaller SUFFICIENT residual test, conditional on the explicitly stated
physical/source algebra. It is not an independence result or a native test.
Only H is ranked: the huge [E;L] matrix need not be formed under these premises. -/
noncomputable section
namespace PTOP.GuardSufficiencyEquationResidual
open Module PTOP.EndLink PTOP.GuardSufficiencyResidual
open PTOP.GuardSufficiencyResidualReduction PTOP.GuardSufficiencyPhysicalLower
open PTOP.GuardSufficiencyCompensation
variable {f E K Z R S : Type*} [Field f] [Field E] [Field K]
  [AddCommGroup Z] [Module f Z] [FiniteDimensional f Z]
  [AddCommGroup R] [Module f R] [AddCommGroup S] [Module f S]

/-- Named added residual: at least860 independent physical equations. -/
def EquationResidual860
    (Vd : (Fin 3680 → f) →ₗ[f] R) (O : (Fin 3680 → f) →ₗ[f] S) : Prop :=
  860 ≤ finrank f (Vd.prod O).range

/-- Pure rank-nullity core for the physical equation test. -/
theorem equation_kernel_upper
    (Vd : (Fin 3680 → f) →ₗ[f] R) (O : (Fin 3680 → f) →ₗ[f] S)
    (AddedEquationResidual860 : EquationResidual860 Vd O) :
    finrank f ↥(Vd.ker ⊓ O.ker) ≤ 2820 := by
  have h := (Vd.prod O).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at h
  have hd : finrank f (Fin 3680 → f) = 3680 := by simp
  unfold EquationResidual860 at AddedEquationResidual860
  omega

/-- Given the intended two guard rank consequences and containment, the
single equation-rank test suffices. These source consequences are not asserted
unconditionally; no source rank/entry construction cost is silently erased. -/
theorem coverage_of_equation_residual
    (Ed : Z →ₗ[f] (Fin 1084 → f)) (Ld : Z →ₗ[f] (Fin 3680 → f))
    (Vd : (Fin 3680 → f) →ₗ[f] R) (O : (Fin 3680 → f) →ₗ[f] S)
    (AddedPhysicalLower : 2824 ≤ finrank f Ld.range)
    (AddedCompensatedLower : 1080 ≤ finrank f (Ld.ker.map Ed))
    (AddedHonestContainment : Ed.ker.map Ld ≤ Vd.ker ⊓ O.ker)
    (AddedEquationResidual860 : EquationResidual860 Vd O) :
    Ed.ker.map Ld = Vd.ker ⊓ O.ker ∧ EndRankResidual Ed Ld Vd O := by
  have he : finrank f Ed.range ≤ 1084 := by
    have h := Submodule.finrank_le Ed.range
    simpa using h
  exact residual_of_guard_rank_bounds Ed Ld Vd O he AddedPhysicalLower
    AddedCompensatedLower (equation_kernel_upper Vd O AddedEquationResidual860)
    AddedHonestContainment

/-- Join the tested G4d consequence and213 aggregate rank to the H-only test.
All exact physical/source factorizations remain ADDED. This is NOT an issued
instance implication; in particular PQ still needs g35's source identification. -/
theorem guard4_coverage_of_equation_residual
    [Algebra f E] [FiniteDimensional f E]
    {X U : Type*} [AddCommGroup X] [Module f X] [AddCommGroup U] [Module f U]
    (g : GuardMatrices f K E)
    (Ed : Z →ₗ[f] (Fin 1084 → f)) (Ld : Z →ₗ[f] (Fin 3680 → f))
    (Vd : (Fin 3680 → f) →ₗ[f] R) (O : (Fin 3680 → f) →ₗ[f] S)
    (own : (Fin 3680 → f) →ₗ[f] (Fin 10 → Fin 112 → f))
    (ownLift : (Fin 10 → Fin 112 → f) →ₗ[f] Z)
    (PQ : (Fin 1023 → E) →ₗ[E] (Fin 261 → E))
    (aggregateSources : (Fin 1023 → E) →ₗ[f] Z)
    (embed : (Fin 261 → E) →ₗ[f] (Fin 3680 → f))
    (localOwn : Z →ₗ[f] X) (aggregate : Z →ₗ[f] U)
    (physical : X × U →ₗ[f] (Fin 3680 → f)) (localLift : X →ₗ[f] Z)
    (sourceColumns : Fin 1080 → Z)
    (AddedTower : finrank f E = 8)
    (AddedOwnSection : (own.comp Ld).comp ownLift = LinearMap.id)
    (AddedAggregateEntries : Ld.comp aggregateSources = embed.comp (PQ.restrictScalars f))
    (AddedAggregateOwnZero : own.comp embed = 0)
    (AddedEmbeddingInjective : Function.Injective embed)
    (AddedPhysicalFactor : Ld = physical.comp (localOwn.prod aggregate))
    (AddedLocalOwn : localOwn.comp localLift = LinearMap.id)
    (AddedLocalAggregate : aggregate.comp localLift = 0)
    (AddedCompensatedAggregate : ∀ i, aggregate (sourceColumns i) = 0)
    (AddedResidualEntries : ∀ i,
      Ed (sourceColumns i-localLift (localOwn (sourceColumns i))) = g.residuals i)
    (AddedHonestContainment : Ed.ker.map Ld ≤ Vd.ker ⊓ O.ker)
    (aggregateRank : finrank E PQ.range = 213) (passed : G4d g)
    (AddedEquationResidual860 : EquationResidual860 Vd O) :
    Ed.ker.map Ld = Vd.ker ⊓ O.ker := by
  have hl := physical_lower2824 Ld own ownLift PQ aggregateSources embed
    AddedTower AddedOwnSection AddedAggregateEntries AddedAggregateOwnZero
    AddedEmbeddingInjective aggregateRank
  have hs := guard4_semantic_kernel_lower g Ed Ld localOwn aggregate physical localLift
    sourceColumns AddedPhysicalFactor AddedLocalOwn AddedLocalAggregate
    AddedCompensatedAggregate AddedResidualEntries passed
  exact (coverage_of_equation_residual Ed Ld Vd O hl hs AddedHonestContainment
    AddedEquationResidual860).1

#print axioms equation_kernel_upper
#print axioms coverage_of_equation_residual
#print axioms guard4_coverage_of_equation_residual
end PTOP.GuardSufficiencyEquationResidual
