import GuardModelChartCore
import GuardSufficiencyChart

/-! The scheduled interpolation chart supplies its actual inverse formula.
No invertibility, rank, or reconstruction equation is added as a premise. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open PTOP.EndLink PTOP.GuardSufficiencySearch PTOP.GuardSufficiencyChart
variable {f : Type*} [Field f] {n : Nat}

theorem scheduled_search_rank (cols : Fin n → Fin n → f)
    (passed : scheduledChart cols) :
    (searchColumns (List.ofFn cols)).rank = n := by
  rw [searchColumns_rank_eq]
  have hs : {v | v ∈ List.ofFn cols} = Set.range cols := by ext v; simp
  rw [hs,scheduled_span_top cols passed,finrank_top]
  simp

theorem scheduled_sum_reconstruct (cols : Fin n → Fin n → f)
    (passed : scheduledChart cols) (y : Fin n → f) :
    let A : Matrix (Fin n) (Fin n) f := fun i j => cols j i
    ∑ j, (A⁻¹.mulVec y) j • cols j = y :=
  searched_sum_reconstruct cols (scheduled_search_rank cols passed) y

theorem smallest_scheduled_reconstruct (cols : Fin 1 → Fin 1 → ZMod 3)
    (passed : scheduledChart cols) (y : Fin 1 → ZMod 3) :
    let A : Matrix (Fin 1) (Fin 1) (ZMod 3) := fun i j => cols j i
    ∑ j, (A⁻¹.mulVec y) j • cols j = y :=
  scheduled_sum_reconstruct cols passed y

#print axioms scheduled_search_rank
#print axioms scheduled_sum_reconstruct
#print axioms smallest_scheduled_reconstruct
end PTOP.GuardModel
