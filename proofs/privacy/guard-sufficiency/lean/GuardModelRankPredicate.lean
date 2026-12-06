import GuardModelRankInstances

/-! Keep rank elaboration generic before supplying challenge-indexed map
bodies. The predicate is exactly range finrank, with no extra premise. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.GuardSufficiencyPrefix
variable {E : Type*} [Field E]
def PrefixRank196 (L : Source E →ₗ[E] Output E) : Prop :=
  Module.finrank E L.range = 196

theorem prefixRank196_of_range (L : Source E →ₗ[E] Output E)
    (h : Module.finrank E L.range = 196) : PrefixRank196 L := h

#print axioms prefixRank196_of_range
end PTOP.GuardModel
