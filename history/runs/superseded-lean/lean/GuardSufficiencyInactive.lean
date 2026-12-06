import GuardSufficiencyAggregate

/-! G4e's used[0] supplies the inactive scalar witness, rather than retaining
an added onto hypothesis. Tail entries and the inactive-coordinate identity
remain explicit source-map identifications. -/
noncomputable section
namespace PTOP.GuardSufficiencyInactive
open PTOP.EndLink PTOP.GuardSufficiencySearch PTOP.GuardSufficiencyAggregate Module
attribute [local instance] Classical.propDecidable Classical.decEq
variable {f K E : Type*} [Field f] [Field K] [Field E]

/-- Keep used[0] from the actual exit test, including every early-stop branch. -/
theorem tailBlocks_witness0 (g : GuardMatrices f K E) (P : Submodule E (Fin 21 → E))
    (inside0 : ∀ ch d, g.tails0 ch d ∈ P) (inside1 : ∀ ch d, g.tails1 ch d ∈ P) :
    ∀ (blocks : List (Fin 2 × Fin 3)) (b : SearchState E 21), Inv b → bspan b ≤ P →
      tailBlocks g b blocks →
      ∃ b', Inv b' ∧ bspan b' ≤ P ∧ b'.rank = 18 ∧ b'.used 0 = true
  | [], b, hi, hb, passed => ⟨b,hi,hb,passed⟩
  | (family,ch)::rest, b, hi, hb, passed => by
      change (if b.rank < 18 then _ else _) at passed
      by_cases hl : b.rank < 18
      · rw [if_pos hl] at passed
        have hc : ∀ v ∈ (if family=0 then List.ofFn (g.tails0 ch)
            else List.ofFn (g.tails1 ch)), v ∈ P := by
          intro v hv
          by_cases hf : family = 0
          · rw [if_pos hf] at hv
            obtain ⟨d,rfl⟩ := List.mem_ofFn.mp hv; exact inside0 ch d
          · rw [if_neg hf] at hv
            obtain ⟨d,rfl⟩ := List.mem_ofFn.mp hv; exact inside1 ch d
        obtain ⟨hi',hb'⟩ := tailColumns_preserve P _ b hi hb hc
        exact tailBlocks_witness0 g P inside0 inside1 rest _ hi' hb' passed.2
      · rw [if_neg hl] at passed
        exact ⟨b,hi,hb,passed⟩

section Source
variable {Z X : Type*} [AddCommGroup Z] [Module E Z] [FiniteDimensional E Z]
  [AddCommGroup X] [Module E X] [FiniteDimensional E X]

/-- A passing tail search gives a prefix-kernel source with inactive output1. -/
theorem guard4_inactive_source (g : GuardMatrices f K E)
    (L : Z →ₗ[E] X) (T : Z →ₗ[E] (Fin 21 → E))
    (AddedTail0KernelEntries : ∀ ch d, ∃ v, L v = 0 ∧ T v = g.tails0 ch d)
    (AddedTail1KernelEntries : ∀ ch d, ∃ v, L v = 0 ∧ T v = g.tails1 ch d)
    (passed : G4e g) : ∃ v, L v = 0 ∧ (T v) 0 = 1 := by
  have h0 : ∀ ch d, g.tails0 ch d ∈ L.ker.map T := by
    intro ch d
    obtain ⟨v,hL,hT⟩ := AddedTail0KernelEntries ch d
    exact ⟨v,hL,hT⟩
  have h1 : ∀ ch d, g.tails1 ch d ∈ L.ker.map T := by
    intro ch d
    obtain ⟨v,hL,hT⟩ := AddedTail1KernelEntries ch d
    exact ⟨v,hL,hT⟩
  obtain ⟨b,hi,hinside,_,hused⟩ := tailBlocks_witness0 g (L.ker.map T) h0 h1 _
    (emptyState E 21) inv_empty (by rw [bspan_empty]; exact bot_le) passed
  have hb : b.basis 0 ∈ L.ker.map T :=
    hinside (Submodule.subset_span ⟨0,hused,rfl⟩)
  obtain ⟨v,hL,hT⟩ := hb
  refine ⟨v,hL,?_⟩
  rw [hT]
  exact (hi.lead 0 hused).1

/-- Remove AddedInactiveWitness from g23 using G4e's own tested pivot.
AddedOutputRank196 and AddedUnbalancedUpper214 are still algebraic premises. -/
theorem guard4_aggregate_rank213_from_pivot (g : GuardMatrices f K E)
    (L : Z →ₗ[E] X) (T : Z →ₗ[E] (Fin 21 → E))
    (inactive : X × (Fin 21 → E) →ₗ[E] E)
    (AddedInactiveCoordinate : ∀ x t, inactive (x,t) = t 0)
    (AddedOutputRank196 : 196 ≤ finrank E L.range)
    (AddedUnbalancedUpper214 : finrank E (L.prod T).range ≤ 214)
    (AddedTail0KernelEntries : ∀ ch d, ∃ v, L v = 0 ∧ T v = g.tails0 ch d)
    (AddedTail1KernelEntries : ∀ ch d, ∃ v, L v = 0 ∧ T v = g.tails1 ch d)
    (passed : G4e g) :
    finrank E ((inactive.comp (L.prod T)).ker.map (L.prod T)) = 213 := by
  obtain ⟨v,_,hv⟩ := guard4_inactive_source g L T AddedTail0KernelEntries
    AddedTail1KernelEntries passed
  apply guard4_aggregate_rank213 g L T inactive v _ AddedOutputRank196
    AddedUnbalancedUpper214 AddedTail0KernelEntries AddedTail1KernelEntries passed
  rw [AddedInactiveCoordinate]
  exact hv
end Source

#print axioms tailBlocks_witness0
#print axioms guard4_inactive_source
#print axioms guard4_aggregate_rank213_from_pivot
end PTOP.GuardSufficiencyInactive
