import GuardSufficiencyResidualQuotient
import Mathlib.Tactic.FieldSimp

/-! Pure compensation algebra beneath the residual. Determinant division is
performed symbolically. Exact map entries and physical factorization remain
named source obligations; no runtime refinement is asserted. -/
noncomputable section
namespace PTOP.GuardSufficiencyCompensation
open Module PTOP.EndLink PTOP.GuardSufficiencyResidualQuotient
variable {K : Type*} [Field K]

def determinant (g d : Fin 2 → K) : K := g 0*d 1-g 1*d 0
def coefficientA (g d z : Fin 2 → K) : K :=
  (z 0*d 1-z 1*d 0)/determinant g d
def coefficientB (g d z : Fin 2 → K) : K :=
  (g 0*z 1-g 1*z 0)/determinant g d

/-- Denominator transport isolated before applying the nonzero test. -/
theorem common_denominator (a b x y den : K) :
    (a/den)*x+(b/den)*y = (a*x+b*y)/den := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,add_div]

/-- Scalar Cramer core, isolated before any finite-coordinate elimination. -/
theorem two_coordinate_inverse (g0 g1 d0 d1 z0 z1 : K)
    (passed : g0*d1-g1*d0 ≠ 0) :
    ((z0*d1-z1*d0)/(g0*d1-g1*d0))*g0 +
      ((g0*z1-g1*z0)/(g0*d1-g1*d0))*d0 = z0 ∧
    ((z0*d1-z1*d0)/(g0*d1-g1*d0))*g1 +
      ((g0*z1-g1*z0)/(g0*d1-g1*d0))*d1 = z1 := by
  constructor
  all_goals rw [common_denominator]
  all_goals apply (div_eq_iff passed).2
  all_goals ring

/-- The exact two gamma coordinates used by semantic_rank; no gamma
nonzeroness beyond its tested determinant and no desired rank premise. -/
theorem gamma_coordinates (g d z : Fin 2 → K)
    (passed : determinant g d ≠ 0) :
    ∀ i, coefficientA g d z*g i + coefficientB g d z*d i = z i := by
  have h := two_coordinate_inverse (g 0) (g 1) (d 0) (d 1) (z 0) (z 1) passed
  intro i
  fin_cases i
  · exact h.1
  · exact h.2

section Source
variable {f Z X U Y : Type*} [Field f]
  [AddCommGroup Z] [Module f Z]
  [AddCommGroup X] [Module f X]
  [AddCommGroup U] [Module f U]
  [AddCommGroup Y] [Module f Y]

/-- Local elimination subtracts the same source combinations as its own
prefix. With a physical factorization through own and aggregate coordinates,
a compensated zero-own direction is physically zero. The factorization is an
explicit unproved source identity until attached to the physical producer. -/
theorem physical_zero_after_local_reduction
    (own : Z →ₗ[f] X) (aggregate : Z →ₗ[f] U) (Ld : Z →ₗ[f] Y)
    (physical : X × U →ₗ[f] Y) (localLift : X →ₗ[f] Z)
    (AddedPhysicalFactor : Ld = physical.comp (own.prod aggregate))
    (AddedLocalOwn : own.comp localLift = LinearMap.id)
    (AddedLocalAggregate : aggregate.comp localLift = 0)
    (z : Z) (AddedCompensatedAggregate : aggregate z = 0) :
    Ld (z-localLift (own z)) = 0 := by
  have ho : own (localLift (own z)) = own z := DFunLike.congr_fun AddedLocalOwn (own z)
  have ha : aggregate (localLift (own z)) = 0 :=
    DFunLike.congr_fun AddedLocalAggregate (own z)
  rw [AddedPhysicalFactor]
  change physical (own (z-localLift (own z)), aggregate (z-localLift (own z))) = 0
  rw [map_sub,map_sub,ho,ha,AddedCompensatedAggregate,sub_self,sub_self]
  exact map_zero physical

/-- Restricting a zero aggregate map to any locally generated span preserves
its zero identity, independently of elimination coefficients or pivot order. -/
theorem aggregate_zero_on_span {I : Type*} (aggregate : Z →ₗ[f] U)
    (columns : I → Z) (AddedCompensatedEntries : ∀ i, aggregate (columns i) = 0) :
    Submodule.span f (Set.range columns) ≤ aggregate.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact AddedCompensatedEntries i
end Source

section Guard
variable {f E Z X U Y : Type*} [Field f] [Field E]
  [AddCommGroup Z] [Module f Z] [FiniteDimensional f Z]
  [AddCommGroup X] [Module f X]
  [AddCommGroup U] [Module f U]
  [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]

/-- S4 lower bound obtained from exact reduction/entry identities. There is
no added physical-zero premise or rank1080 premise in this statement. -/
theorem guard4_semantic_kernel_lower (g : GuardMatrices f K E)
    (Ed : Z →ₗ[f] (Fin 1084 → f)) (Ld : Z →ₗ[f] Y)
    (own : Z →ₗ[f] X) (aggregate : Z →ₗ[f] U)
    (physical : X × U →ₗ[f] Y) (localLift : X →ₗ[f] Z)
    (sourceColumns : Fin 1080 → Z)
    (AddedPhysicalFactor : Ld = physical.comp (own.prod aggregate))
    (AddedLocalOwn : own.comp localLift = LinearMap.id)
    (AddedLocalAggregate : aggregate.comp localLift = 0)
    (AddedCompensatedAggregate : ∀ i, aggregate (sourceColumns i) = 0)
    (AddedResidualEntries : ∀ i,
      Ed (sourceColumns i-localLift (own (sourceColumns i))) = g.residuals i)
    (passed : G4d g) : 1080 ≤ finrank f (Ld.ker.map Ed) := by
  let directions := fun i => sourceColumns i-localLift (own (sourceColumns i))
  have hz : ∀ i, Ld (directions i) = 0 := fun i =>
    physical_zero_after_local_reduction own aggregate Ld physical localLift
      AddedPhysicalFactor AddedLocalOwn AddedLocalAggregate
      (sourceColumns i) (AddedCompensatedAggregate i)
  obtain ⟨hn,hr⟩ := guard4_compensated_rank1080 g Ed Ld directions hz AddedResidualEntries passed
  have he := Submodule.finrank_mono (Submodule.map_mono hn (f:=Ed))
  omega
end Guard

#print axioms common_denominator
#print axioms two_coordinate_inverse
#print axioms gamma_coordinates
#print axioms physical_zero_after_local_reduction
#print axioms aggregate_zero_on_span
#print axioms guard4_semantic_kernel_lower
end PTOP.GuardSufficiencyCompensation
