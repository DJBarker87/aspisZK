import GuardSufficiencyResidualReduction

/-! E4's pure rank squeeze. The same rank bounds that close the end guard
force the early image to fill its ambient space. No searched-chart premise. -/
noncomputable section
namespace PTOP.GuardModel
open Module PTOP.GuardSufficiencyResidualReduction
variable {f Z D Y : Type*} [Field f]
  [AddCommGroup Z] [Module f Z] [FiniteDimensional f Z]
  [AddCommGroup D] [Module f D] [FiniteDimensional f D]
  [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]

 theorem early_onto_of_rank_bounds (Ed : Z →ₗ[f] D) (Ld : Z →ₗ[f] Y)
    (p s q : Nat) (physicalLower : p ≤ finrank f Ld.range)
    (compensatedLower : s ≤ finrank f (Ld.ker.map Ed))
    (honestUpper : finrank f (Ed.ker.map Ld) ≤ q)
    (gap : q+finrank f D ≤ s+p) : Function.Surjective Ed := by
  have exchange := rank_exchange Ed Ld
  have upper := Submodule.finrank_le Ed.range
  have dim : finrank f Ed.range=finrank f D := by omega
  have top : Ed.range=⊤ := Submodule.eq_of_le_of_finrank_eq le_top (by simpa using dim)
  exact LinearMap.range_eq_top.mp top

 theorem smallest_early_rank_squeeze :
    Function.Surjective (LinearMap.id : ZMod 3 →ₗ[ZMod 3] ZMod 3) := by
  apply early_onto_of_rank_bounds (LinearMap.id : ZMod 3 →ₗ[ZMod 3] ZMod 3)
    (0 : ZMod 3 →ₗ[ZMod 3] ZMod 3) 0 1 0
  · exact Nat.zero_le _
  · simp
  · have hm : (LinearMap.id : ZMod 3 →ₗ[ZMod 3] ZMod 3).ker.map
        (0 : ZMod 3 →ₗ[ZMod 3] ZMod 3)=⊥ := by
      apply le_antisymm
      · rintro y ⟨x,hx,h⟩
        change y=0
        exact h.symm
      · exact bot_le
    rw [hm]
    simp
  · simp

#print axioms early_onto_of_rank_bounds
#print axioms smallest_early_rank_squeeze
end PTOP.GuardModel
