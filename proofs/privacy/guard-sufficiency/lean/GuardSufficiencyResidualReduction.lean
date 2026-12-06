import GuardSufficiencyAggregate
import GuardSufficiencyResidual

/-! Residual-first reduction. These are exact linear-algebra statements, not
claims that the frozen native guards supply the retained map identities or
rank lower bounds. No independence at the issued instance is asserted. -/
noncomputable section
namespace PTOP.GuardSufficiencyResidualReduction
open Module PTOP.GuardSufficiencyAggregate PTOP.GuardSufficiencyResidual
variable {f Z D Y R S W Q : Type*} [Field f]
  [AddCommGroup Z] [Module f Z] [FiniteDimensional f Z]
  [AddCommGroup D] [Module f D] [FiniteDimensional f D]
  [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]
  [AddCommGroup R] [Module f R] [AddCommGroup S] [Module f S]

/-- Exact rank accounting on the SAME source and maps. No rank numerals,
physical decomposition or guard hypothesis is smuggled into this identity. -/
theorem rank_exchange (Ed : Z →ₗ[f] D) (Ld : Z →ₗ[f] Y) :
    finrank f (Ed.ker.map Ld) + finrank f Ed.range =
      finrank f (Ld.ker.map Ed) + finrank f Ld.range := by
  have a := paired_rank Ed Ld
  have b := paired_rank Ld Ed
  have same : finrank f (Ed.prod Ld).range = finrank f (Ld.prod Ed).range := by
    have a := (Ed.prod Ld).finrank_range_add_finrank_ker
    have b := (Ld.prod Ed).finrank_range_add_finrank_ker
    rw [LinearMap.ker_prod] at a b
    rw [inf_comm Ld.ker Ed.ker] at b
    omega
  omega

/-- The old R_EEnd is redundant once these intended guard consequences and
honest containment are attached. Only an UPPER bound on rank E is needed.
The 2824/1080/2820 premises are explicitly added algebra, not dictionaries. -/
theorem residual_of_guard_rank_bounds (Ed : Z →ₗ[f] D) (Ld : Z →ₗ[f] Y)
    (Vd : Y →ₗ[f] R) (O : Y →ₗ[f] S)
    (AddedEarlyUpper : finrank f Ed.range ≤ 1084)
    (AddedPhysicalLower : 2824 ≤ finrank f Ld.range)
    (AddedCompensatedLower : 1080 ≤ finrank f (Ld.ker.map Ed))
    (AddedEquationUpper : finrank f ↥(Vd.ker ⊓ O.ker) ≤ 2820)
    (AddedHonestContainment : Ed.ker.map Ld ≤ Vd.ker ⊓ O.ker) :
    Ed.ker.map Ld = Vd.ker ⊓ O.ker ∧ EndRankResidual Ed Ld Vd O := by
  have exchange := rank_exchange Ed Ld
  have lower : 2820 ≤ finrank f (Ed.ker.map Ld) := by omega
  have le := Submodule.finrank_mono AddedHonestContainment
  have eqdim : finrank f (Ed.ker.map Ld) = finrank f ↥(Vd.ker ⊓ O.ker) := by omega
  exact ⟨subspace_eq_of_same_dimension _ _ AddedHonestContainment eqdim, eqdim⟩

section Cancellation
variable [AddCommGroup W] [Module f W] [AddCommGroup Q] [Module f Q]

/-- Reuse the compensated directions searched by G4d: if their early image
is the kernel of a four-coordinate quotient, 1084 early equations can be
replaced by that quotient in the end-image test. All exact maps are retained. -/
theorem kernel_image_after_cancellation (Ed : Z →ₗ[f] D) (Ld : Z →ₗ[f] Y)
    (directions : W →ₗ[f] Z) (quotient : D →ₗ[f] Q)
    (AddedCompensatedZero : Ld.comp directions = 0)
    (AddedQuotientKernel : (Ed.comp directions).range = quotient.ker) :
    Ed.ker.map Ld = (quotient.comp Ed).ker.map Ld := by
  apply le_antisymm
  · rintro y ⟨z,hz,rfl⟩
    refine ⟨z,?_,rfl⟩
    change quotient (Ed z) = 0
    change Ed z = 0 at hz
    rw [hz,map_zero]
  · rintro y ⟨z,hz,rfl⟩
    have hz' : Ed z ∈ (Ed.comp directions).range := by
      rw [AddedQuotientKernel]
      exact hz
    obtain ⟨w,hw⟩ := hz'
    refine ⟨z - directions w,?_,?_⟩
    · change Ed (z - directions w) = 0
      change Ed (directions w) = Ed z at hw
      rw [map_sub,hw,sub_self]
    · have hn : Ld (directions w) = 0 := DFunLike.congr_fun AddedCompensatedZero w
      rw [map_sub,hn,sub_zero]
end Cancellation

#print axioms rank_exchange
#print axioms residual_of_guard_rank_bounds
#print axioms kernel_image_after_cancellation
end PTOP.GuardSufficiencyResidualReduction
