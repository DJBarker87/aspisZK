import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-! Pure common-own-map calculation. Balancing at two inactive rows changes
columns by a column operation. No native field/order/raw-weight dictionary or
search-rank attachment is assumed to have been discharged. -/
noncomputable section
namespace PTOP.GuardSufficiencyOwn
variable {f Row V W U : Type*} [Field f] [AddCommGroup V] [Module f V]
  [AddCommGroup W] [Module f W] [AddCommGroup U] [Module f U]

open scoped Classical

/-- Pure subtraction core isolated after g07's scalar-inference error. -/
theorem difference_rebase (a b c : V) : (a - b) - (c - b) = a - c := by abel

def balancedColumn (raw : Row → V) (inactive : Set Row) (pivot r : Row) : V :=
  if r ∈ inactive then raw r - raw pivot else raw r

/-- Pure column identity isolated before retrying the span transport. -/
theorem balanced_rebase (raw : Row → V) (inactive : Set Row) (p q r : Row)
    (hq : q ∈ inactive) (hr : r ∈ inactive) :
    balancedColumn raw inactive q r =
      balancedColumn raw inactive p r - balancedColumn raw inactive p q := by
  simp only [balancedColumn, if_pos hq, if_pos hr]
  abel

/-- Changing an inactive balancing row is a column operation, even when the
observation map is deficient. The direction uses only the new row's inactivity. -/
theorem balanced_span_le (raw : Row → V) (inactive : Set Row) (p q : Row)
    (AddedNewPivotInactive : q ∈ inactive) :
    Submodule.span f (Set.range (balancedColumn raw inactive q)) ≤
      Submodule.span f (Set.range (balancedColumn raw inactive p)) := by
  apply Submodule.span_le.mpr
  rintro x ⟨r, rfl⟩
  change balancedColumn raw inactive q r ∈ Submodule.span f (Set.range (balancedColumn raw inactive p))
  have hrmem : balancedColumn raw inactive p r ∈ Submodule.span f (Set.range (balancedColumn raw inactive p)) := Submodule.subset_span ⟨r,rfl⟩
  by_cases hr : r ∈ inactive
  · rw [balanced_rebase raw inactive p q r AddedNewPivotInactive hr]
    exact Submodule.sub_mem _ hrmem (Submodule.subset_span ⟨q,rfl⟩)
  · have he : balancedColumn raw inactive q r = balancedColumn raw inactive p r := by
      simp only [balancedColumn, if_neg hr]
    rw [he]
    exact hrmem

/-- The full private own-image is independent of the chosen inactive pivot. -/
theorem balanced_span_eq (raw : Row → V) (inactive : Set Row) (p q : Row)
    (AddedOldPivotInactive : p ∈ inactive) (AddedNewPivotInactive : q ∈ inactive) :
    Submodule.span f (Set.range (balancedColumn raw inactive p)) =
      Submodule.span f (Set.range (balancedColumn raw inactive q)) := by
  exact le_antisymm (balanced_span_le raw inactive q p AddedOldPivotInactive)
    (balanced_span_le raw inactive p q AddedNewPivotInactive)

/-- Omitting the dependent pivot removes only a zero column. -/
theorem omit_pivot_span (raw : Row → V) (inactive : Set Row) (p : Row)
    (AddedPivotInactive : p ∈ inactive) :
    Submodule.span f (Set.range (fun r : {r : Row // r ≠ p} => balancedColumn raw inactive p r)) =
      Submodule.span f (Set.range (balancedColumn raw inactive p)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨r,rfl⟩
    exact Submodule.subset_span ⟨r.val,rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨r,rfl⟩
    by_cases hr : r = p
    · subst r
      simp only [balancedColumn, if_pos AddedPivotInactive, sub_self]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨r,hr⟩,rfl⟩

/-- Full rank of one own chart, its inclusion in the private image, and the
trace guard's rank equality imply full eligible rank. No full-width assumption
is put on the trace target. All still-unattached dictionaries are named. -/
theorem coupled_guards_force_full_rank [FiniteDimensional f V]
    (chart : W →ₗ[f] V) (privateMap : U →ₗ[f] V) (eligible : U →ₗ[f] V)
    (AddedOwnChartOnto : Function.Surjective chart)
    (AddedOwnChartInPrivate : chart.range ≤ privateMap.range)
    (AddedTraceImageInPrivate : eligible.range ≤ privateMap.range)
    (TraceGuardRank : Module.finrank f eligible.range = Module.finrank f privateMap.range) :
    Function.Surjective privateMap ∧ Function.Surjective eligible := by
  have hp : Function.Surjective privateMap := by
    intro y
    obtain ⟨x,hx⟩ := AddedOwnChartOnto y
    exact AddedOwnChartInPrivate ⟨x,hx⟩
  have he : eligible.range = privateMap.range :=
    Submodule.eq_of_le_of_finrank_eq AddedTraceImageInPrivate TraceGuardRank
  constructor
  · exact hp
  · intro y
    have hy : y ∈ eligible.range := by rw [he]; exact hp y
    exact hy

#print axioms difference_rebase
#print axioms balanced_rebase
#print axioms balanced_span_le
#print axioms balanced_span_eq
#print axioms omit_pivot_span
#print axioms coupled_guards_force_full_rank
end PTOP.GuardSufficiencyOwn
