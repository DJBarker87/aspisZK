import GuardSufficiencyPQSource

/-! The concrete final64/free-original/free-folded/21-tail projection is
E-linear, as required by g112's select parameter. No native table binding. -/
noncomputable section
namespace PTOP.GuardSufficiencyPQLinear
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord
open PTOP.GuardSufficiencyPQBlock
variable {E : Type*} [Field E]

def select {n nq : ℕ} (cx cy lx ly : Fin nq → E) :
    FoldSlots E n nq →ₗ[E] (Prefix E n nq × (Fin 21 → E)) where
  toFun := selectedPQ cx cy lx ly
  map_add' u v := by
    apply Prod.ext
    · apply Prod.ext (by rfl)
      apply Prod.ext
      · funext ch i
        fin_cases ch <;> simp [selectedPQ,phi,add_div] <;> ring
      · funext ch i
        fin_cases ch <;> simp [selectedPQ,psi,add_div] <;> ring
    · funext k
      dsimp only [selectedPQ]
      split_ifs <;> simp_all
  map_smul' a v := by
    apply Prod.ext
    · apply Prod.ext (by rfl)
      apply Prod.ext
      · funext ch i
        fin_cases ch <;> simp [selectedPQ,phi,smul_eq_mul] <;> ring
      · funext ch i
        fin_cases ch <;> simp [selectedPQ,psi,smul_eq_mul] <;> ring
    · funext k
      dsimp only [selectedPQ]
      split_ifs <;> simp_all

/-- This is the actual g112 select type at64/22, with no arbitrary projection. -/
theorem select_apply {n nq : ℕ} (cx cy lx ly : Fin nq → E) (v : FoldSlots E n nq) :
    select cx cy lx ly v = selectedPQ cx cy lx ly v := rfl

#print axioms select
#print axioms select_apply
end PTOP.GuardSufficiencyPQLinear
