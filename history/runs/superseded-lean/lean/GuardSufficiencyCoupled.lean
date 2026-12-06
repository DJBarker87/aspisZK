import GuardSufficiencySearch
import GuardSufficiencyOwn

/-! Source-shaped coupling of guard4's searched own chart and the trace guard.
All native raw-array, row-inactivity, selected-column and linear-map identities
remain named premises. Rank numerals are not used as substitutes for them. -/
noncomputable section
namespace PTOP.GuardSufficiencyCoupled
open PTOP.EndLink PTOP.GuardSufficiencySearch PTOP.GuardSufficiencyOwn
open Module
variable {f K E U : Type*} [Field f] [Field K] [Field E]
  [AddCommGroup U] [Module f U]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Generic membership core; avoid enumerating the concrete112-column list. -/
theorem ofFn_membership_eq_range {n : Nat} {V : Type*} (v : Fin n → V) :
    {x | x ∈ List.ofFn v} = Set.range v := by
  ext x
  simp only [Set.mem_setOf_eq, List.mem_ofFn, Set.mem_range]

/-- G4b is never vacuous for every lane: the 1080-element schedule visits the
lane at index0. No claim that every lane is visited is needed. -/
theorem guard4_has_full_own_span (g : GuardMatrices f K E) (passed : G4b g) :
    Submodule.span f (Set.range (g.own (g.semanticLane 0))) = ⊤ := by
  have rank := passed (g.semanticLane 0) ⟨0,rfl⟩
  rw [searchColumns_rank_eq] at rank
  have hset : {v | v ∈ List.ofFn (g.own (g.semanticLane 0))} =
      Set.range (g.own (g.semanticLane 0)) := ofFn_membership_eq_range _
  rw [hset] at rank
  apply Submodule.eq_of_le_of_finrank_eq le_top
  simpa only [finrank_top, finrank_pi, Fintype.card_fin] using rank

/-- Native guard4 balances at0 while the trace-private chart balances at1023.
Inactive-pivot invariance now supplies this part of their common-map bridge. -/
theorem guard4_forces_private_span (g : GuardMatrices f K E)
    (raw : Fin 1024 → Fin 112 → f) (inactive : Set (Fin 1024))
    (ownRows : Fin 112 → Fin 1024)
    (AddedRow0Inactive : (0 : Fin 1024) ∈ inactive)
    (AddedRow1023Inactive : (1023 : Fin 1024) ∈ inactive)
    (AddedOwnEntries : ∀ j, g.own (g.semanticLane 0) j =
      balancedColumn raw inactive 0 (ownRows j))
    (passed : G4b g) :
    Submodule.span f (Set.range (fun r : {r : Fin 1024 // r ≠ 1023} =>
      balancedColumn raw inactive 1023 r)) = ⊤ := by
  rw [omit_pivot_span raw inactive 1023 AddedRow1023Inactive]
  rw [← balanced_span_eq raw inactive 0 1023 AddedRow0Inactive AddedRow1023Inactive]
  have hle : Submodule.span f (Set.range (g.own (g.semanticLane 0))) ≤
      Submodule.span f (Set.range (balancedColumn raw inactive 0)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [AddedOwnEntries j]
    exact Submodule.subset_span ⟨ownRows j,rfl⟩
  rw [guard4_has_full_own_span g passed] at hle
  exact le_antisymm le_top hle

/-- Under entry/map dictionaries, both actual abstract guard rank conditions
force a full112 eligible map; the deficient private target is excluded. -/
theorem coupled_abstract_guards_onto (g : GuardMatrices f K E)
    (raw : Fin 1024 → Fin 112 → f) (inactive : Set (Fin 1024))
    (ownRows : Fin 112 → Fin 1024)
    (privateMap eligible : U →ₗ[f] (Fin 112 → f))
    (AddedRow0Inactive : (0 : Fin 1024) ∈ inactive)
    (AddedRow1023Inactive : (1023 : Fin 1024) ∈ inactive)
    (AddedOwnEntries : ∀ j, g.own (g.semanticLane 0) j =
      balancedColumn raw inactive 0 (ownRows j))
    (AddedPrivateMapRange : privateMap.range =
      Submodule.span f (Set.range (fun r : {r : Fin 1024 // r ≠ 1023} =>
        balancedColumn raw inactive 1023 r)))
    (AddedEligibleContainment : eligible.range ≤ privateMap.range)
    (TraceGuardRank : finrank f eligible.range = finrank f privateMap.range)
    (Guard4OwnPass : G4b g) : Function.Surjective eligible := by
  have hp : privateMap.range = ⊤ := AddedPrivateMapRange.trans
    (guard4_forces_private_span g raw inactive ownRows AddedRow0Inactive
      AddedRow1023Inactive AddedOwnEntries Guard4OwnPass)
  apply LinearMap.range_eq_top.mp
  have he := Submodule.eq_of_le_of_finrank_eq AddedEligibleContainment TraceGuardRank
  exact he.trans hp

#print axioms ofFn_membership_eq_range
#print axioms guard4_has_full_own_span
#print axioms guard4_forces_private_span
#print axioms coupled_abstract_guards_onto
end PTOP.GuardSufficiencyCoupled
