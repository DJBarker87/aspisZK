import GuardSufficiencySearch
import GuardSufficiencyTail

/-! The abstract guard4 execution must visit family1 if its actual family0
tails have the symbolic zero suffix. No upper bound on native runtime or whole
PQ-rank claim is made here. -/
noncomputable section
namespace PTOP.GuardSufficiencyFamilyVisit
open PTOP.EndLink PTOP.GuardSufficiencySearch PTOP.GuardSufficiencyTail
open Module
variable {f K E : Type*} [Field f] [Field K] [Field E]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Pure counter/subspace core: a valid stored echelon basis inside a small
subspace cannot already have reached the tail's stopping rank. -/
theorem rank_lt_stop (P : Submodule E (Fin 21 → E)) (small : finrank E P < 18)
    (b : SearchState E 21) (inv : Inv b) (inside : bspan b ≤ P) : b.rank < 18 := by
  rw [inv_rank inv]
  exact lt_of_le_of_lt (Submodule.finrank_mono inside) small

/-- Singleton-span core isolated after g12's theorem-projection spelling error. -/
theorem singleton_inside (P : Submodule E (Fin 21 → E)) (v : Fin 21 → E)
    (hv : v ∈ P) : Submodule.span E {v} ≤ P := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact hv

/-- Prefix subtraction and normalization in the actual abstract tailColumns
preserve subspace membership and its rank invariant. -/
theorem tailColumns_inside (P : Submodule E (Fin 21 → E)) (small : finrank E P < 18) :
    ∀ (cols : List (Fin 21 → E)) (b : SearchState E 21),
      Inv b → bspan b ≤ P → (∀ v ∈ cols, v ∈ P) →
      Inv (tailColumns b cols) ∧ bspan (tailColumns b cols) ≤ P
  | [], b, hi, hb, _ => ⟨hi,hb⟩
  | v::vs, b, hi, hb, hc => by
      have hl := rank_lt_stop P small b hi hb
      rw [tailColumns, if_pos hl]
      obtain ⟨hi', hs⟩ := insert_step hi v
      have hb' : bspan (insertColumn b v) ≤ P := by
        rw [hs]
        exact sup_le hb (singleton_inside P v (hc v (by simp)))
      exact tailColumns_inside P small vs _ hi' hb' (fun w hw => hc w (by simp [hw]))

/-- A non-stopped channel tests its family chart before inserting any tail. -/
theorem tailBlocks_next (g : GuardMatrices f K E) (b : SearchState E 21)
    (family : Fin 2) (channel : Fin 3) (rest : List (Fin 2 × Fin 3))
    (small : b.rank < 18) (passed : tailBlocks g b ((family,channel)::rest)) :
    scheduledChart (g.interpolation family) ∧
      tailBlocks g (tailColumns b (if family=0 then List.ofFn (g.tails0 channel)
        else List.ofFn (g.tails1 channel))) rest := by
  change (if b.rank < 18 then _ else _) at passed
  rwa [if_pos small] at passed

/-- This closes the visit gap of S2 under the precise table-entry identification
AddedFamily0Suffix, not under a desired rank or visit premise. -/
theorem guard4_checks_both_families (g : GuardMatrices f K E)
    (AddedFamily0Suffix : ∀ channel d, suffix (g.tails0 channel d) = 0)
    (passed : G4e g) :
    scheduledChart (g.interpolation 0) ∧ scheduledChart (g.interpolation 1) := by
  let P : Submodule E (Fin 21 → E) := (suffix (E:=E)).ker
  have small : finrank E P < 18 := by
    rw [show P = (suffix (E:=E)).ker from rfl, suffix_kernel_dimension]
    omega
  have hmem (ch : Fin 3) : ∀ v ∈ List.ofFn (g.tails0 ch), v ∈ P := by
    intro v hv
    obtain ⟨d,rfl⟩ := List.mem_ofFn.mp hv
    exact AddedFamily0Suffix ch d
  let b0 := emptyState E 21
  have hi0 : Inv b0 := inv_empty
  have hp0 : bspan b0 ≤ P := by rw [bspan_empty]; exact bot_le
  let b1 := tailColumns b0 (List.ofFn (g.tails0 0))
  obtain ⟨hi1,hp1⟩ := tailColumns_inside P small _ b0 hi0 hp0 (hmem 0)
  let b2 := tailColumns b1 (List.ofFn (g.tails0 1))
  obtain ⟨hi2,hp2⟩ := tailColumns_inside P small _ b1 hi1 hp1 (hmem 1)
  let b3 := tailColumns b2 (List.ofFn (g.tails0 2))
  obtain ⟨hi3,hp3⟩ := tailColumns_inside P small _ b2 hi2 hp2 (hmem 2)
  obtain ⟨chart0,h1⟩ := tailBlocks_next g b0 0 0 _ (rank_lt_stop P small b0 hi0 hp0) passed
  obtain ⟨_,h2⟩ := tailBlocks_next g b1 0 1 _ (rank_lt_stop P small b1 hi1 hp1) h1
  obtain ⟨_,h3⟩ := tailBlocks_next g b2 0 2 _ (rank_lt_stop P small b2 hi2 hp2) h2
  exact ⟨chart0,(tailBlocks_next g b3 1 0 _ (rank_lt_stop P small b3 hi3 hp3) h3).1⟩

#print axioms singleton_inside
#print axioms rank_lt_stop
#print axioms tailColumns_inside
#print axioms tailBlocks_next
#print axioms guard4_checks_both_families
end PTOP.GuardSufficiencyFamilyVisit
