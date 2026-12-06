import GuardSufficiencySearch
import GuardSufficiencyBalanceRank

/-! Aggregate-rank cores. G4e supplies a lower bound on the image of its tails;
source-specific prefix rank and whole-map upper bound are explicitly ADDED,
not discharged by this file. -/
noncomputable section
namespace PTOP.GuardSufficiencyAggregate
open PTOP.EndLink PTOP.GuardSufficiencySearch PTOP.GuardSufficiencyBalanceRank
open Module
attribute [local instance] Classical.propDecidable Classical.decEq
variable {f K E : Type*} [Field f] [Field K] [Field E]

/-- This invariant also covers early stop; every inserted tail remains in P. -/
theorem tailColumns_preserve (P : Submodule E (Fin 21 → E)) :
    ∀ (cols : List (Fin 21 → E)) (b : SearchState E 21),
      Inv b → bspan b ≤ P → (∀ v ∈ cols, v ∈ P) →
      Inv (tailColumns b cols) ∧ bspan (tailColumns b cols) ≤ P
  | [], b, hi, hb, _ => ⟨hi,hb⟩
  | v::vs, b, hi, hb, hc => by
      rw [tailColumns]
      split_ifs with hl
      · obtain ⟨hi', hs⟩ := insert_step hi v
        have hb' : bspan (insertColumn b v) ≤ P := by
          rw [hs]
          apply sup_le hb
          rw [Submodule.span_singleton_le_iff_mem]
          exact hc v (by simp)
        exact tailColumns_preserve P vs _ hi' hb' (fun w hw => hc w (by simp [hw]))
      · exact ⟨hi,hb⟩

/-- A passing block trace ends in a valid eighteen-pivot basis inside P. -/
theorem tailBlocks_witness (g : GuardMatrices f K E) (P : Submodule E (Fin 21 → E))
    (inside0 : ∀ ch d, g.tails0 ch d ∈ P) (inside1 : ∀ ch d, g.tails1 ch d ∈ P) :
    ∀ (blocks : List (Fin 2 × Fin 3)) (b : SearchState E 21), Inv b → bspan b ≤ P →
      tailBlocks g b blocks → ∃ b', Inv b' ∧ bspan b' ≤ P ∧ b'.rank = 18
  | [], b, hi, hb, passed => ⟨b,hi,hb,passed.1⟩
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
        exact tailBlocks_witness g P inside0 inside1 rest _ hi' hb' passed.2
      · rw [if_neg hl] at passed
        exact ⟨b,hi,hb,passed.1⟩

/-- The G4e stopping test supplies rank>=18 without demanding every tail visit. -/
theorem G4e_rank_lower (g : GuardMatrices f K E) (P : Submodule E (Fin 21 → E))
    (AddedTails0Inside : ∀ ch d, g.tails0 ch d ∈ P)
    (AddedTails1Inside : ∀ ch d, g.tails1 ch d ∈ P)
    (passed : G4e g) : 18 ≤ finrank E P := by
  obtain ⟨b,hi,hb,hr⟩ := tailBlocks_witness g P AddedTails0Inside AddedTails1Inside _
    (emptyState E 21) inv_empty (by rw [bspan_empty]; exact bot_le) passed
  rw [← hr, inv_rank hi]
  exact Submodule.finrank_mono hb

section RankSplit
variable {Z X Y : Type*} [AddCommGroup Z] [Module E Z] [FiniteDimensional E Z]
  [AddCommGroup X] [Module E X] [FiniteDimensional E X]
  [AddCommGroup Y] [Module E Y] [FiniteDimensional E Y]

/-- Rank of a paired map is prefix rank plus tail rank on the prefix kernel. -/
theorem paired_rank (L : Z →ₗ[E] X) (T : Z →ₗ[E] Y) :
    finrank E (L.prod T).range = finrank E L.range + finrank E (L.ker.map T) := by
  have hk : ((T.domRestrict L.ker).ker).map L.ker.subtype = L.ker ⊓ T.ker := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩; exact ⟨v.property,hv⟩
    · rintro ⟨hz,ht⟩; exact ⟨⟨z,hz⟩,ht,rfl⟩
  have hT := (T.domRestrict L.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hT
  have hd : finrank E ((T.domRestrict L.ker).ker) = finrank E ↥(L.ker ⊓ T.ker) := by
    rw [← hk, Submodule.finrank_map_subtype_eq]
  rw [hd] at hT
  have hL := L.finrank_range_add_finrank_ker
  have hLT := (L.prod T).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at hLT
  omega

/-- Guard4's eighteen independent tails in the prefix kernel, plus an added
196-dimensional output prefix and added214 upper bound, give balanced rank213.
The two added rank facts are algebraic obligations, not source dictionaries. -/
theorem guard4_aggregate_rank213 (g : GuardMatrices f K E)
    (L : Z →ₗ[E] X) (T : Z →ₗ[E] (Fin 21 → E))
    (inactive : X × (Fin 21 → E) →ₗ[E] E) (z : Z)
    (AddedInactiveWitness : inactive ((L.prod T) z) = 1)
    (AddedOutputRank196 : 196 ≤ finrank E L.range)
    (AddedUnbalancedUpper214 : finrank E (L.prod T).range ≤ 214)
    (AddedTail0KernelEntries : ∀ ch d, ∃ v, L v = 0 ∧ T v = g.tails0 ch d)
    (AddedTail1KernelEntries : ∀ ch d, ∃ v, L v = 0 ∧ T v = g.tails1 ch d)
    (passed : G4e g) :
    finrank E ((inactive.comp (L.prod T)).ker.map (L.prod T)) = 213 := by
  have h0 : ∀ ch d, g.tails0 ch d ∈ L.ker.map T := by
    intro ch d
    obtain ⟨v,hL,hT⟩ := AddedTail0KernelEntries ch d
    exact ⟨v,hL,hT⟩
  have h1 : ∀ ch d, g.tails1 ch d ∈ L.ker.map T := by
    intro ch d
    obtain ⟨v,hL,hT⟩ := AddedTail1KernelEntries ch d
    exact ⟨v,hL,hT⟩
  have tailLower := G4e_rank_lower g (L.ker.map T) h0 h1 passed
  have splitRank := paired_rank L T
  have hr : finrank E (L.prod T).range = 214 := by omega
  exact balanced_rank_213 (L.prod T) inactive z AddedInactiveWitness hr
end RankSplit

#print axioms tailColumns_preserve
#print axioms tailBlocks_witness
#print axioms G4e_rank_lower
#print axioms paired_rank
#print axioms guard4_aggregate_rank213
end PTOP.GuardSufficiencyAggregate
