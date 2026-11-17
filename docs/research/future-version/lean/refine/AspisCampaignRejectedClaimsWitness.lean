import AspisSecondFoldConflict
import AspisCampaignSourceObservations

/-! Round 19. Closed algebraic witness supporting the native rejected-run
counterexample. This is not a whole emitted-verifier counterexample theorem:
the concrete native source runs and reference model evaluation are recorded
separately. No authentication or caller-success premise is hidden here. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.RejectedClaimsWitness
open AspisRefine AspisR1
open scoped BigOperators
abbrev E := AspisWideTower.WideExact

/-- Only occurrence one, slot zero differs. Query one selects slot one. -/
def payload (j : Fin 22) (slot : Fin 4) : E :=
  if j = 1 ∧ slot = 0 then 1 else 0

/-- The model selects the first occurrence of each shared parent. -/
def first (j : Fin 22) : Fin 22 := ⟨j.val / 4 * 4, by omega⟩

theorem first_ne_one (j : Fin 22) : first j ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  change j.val / 4 * 4 = 1 at hv
  omega

theorem recovered_zero (j : Fin 22) (slot : Fin 4) :
    payload (first j) slot = 0 := by
  simp only [payload, first_ne_one, false_and, ite_false]

/-- The selected value entering rhs1 is zero even at the changed occurrence.
Thus first-fold equality need not detect this particular conflict. -/
theorem selected_zero (j : Fin 22) :
    payload j ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ = 0 := by
  by_cases h : j = 1
  · subst j
    simp [payload]
  · simp only [payload, h, false_and, ite_false]

/-- At alpha=0 and rho=1, the source's occurrence-wise channel dot is 1/4.
This isolates the conflict without reducing any concrete geometric recurrence. -/
theorem occurrence_sum :
    (∑ j : Fin 22, finalCubic (0:E)
      (finalSharedChannels 0 0 0 (payload j))) = 1 / 4 := by
  rw [Finset.sum_eq_single (1 : Fin 22)]
  · norm_num [finalCubic, finalSharedChannels, payload]
  · intro j _ h
    simp [finalCubic, finalSharedChannels, payload, h]
  · simp

/-- The corresponding first-occurrence dot is zero. -/
theorem recovered_sum :
    (∑ j : Fin 22, finalCubic (0:E)
      (finalSharedChannels 0 0 0 (payload (first j)))) = 0 := by
  simp [finalCubic, finalSharedChannels, recovered_zero]

theorem claims_differ :
    (∑ j : Fin 22, finalCubic (0:E)
      (finalSharedChannels 0 0 0 (payload j))) ≠
    (∑ j : Fin 22, finalCubic (0:E)
      (finalSharedChannels 0 0 0 (payload (first j)))) := by
  rw [occurrence_sum, recovered_sum]
  have hb : (4 : AspisV8R15.ExactTowerBase.M31Exact) ≠ 0 := by decide
  have h4 : (4 : E) ≠ 0 := by
    have h := (algebraMap AspisV8R15.ExactTowerBase.M31Exact E).injective.ne hb
    simpa only [map_ofNat, map_zero] using h
  exact div_ne_zero one_ne_zero h4

/-- The two native witness errors have different emitted application logs.
Both still map to the same InvalidInstructionData constructor at error(). -/
theorem error_text_separates :
    SourceObservations.errorText .Relation ≠ SourceObservations.errorText .Merkle := by
  intro h
  have hl := congrArg (fun s : Aeneas.Std.Str => s.val.length) h
  norm_num [SourceObservations.errorText, Aeneas.Std.toStr,
    Aeneas.Std.ByteArray.length_toList] at hl

set_option pp.fullNames true
#check @first_ne_one
#print axioms first_ne_one
#check @recovered_zero
#print axioms recovered_zero
#check @selected_zero
#print axioms selected_zero
#check @occurrence_sum
#print axioms occurrence_sum
#check @recovered_sum
#print axioms recovered_sum
#check @claims_differ
#print axioms claims_differ
#check @error_text_separates
#print axioms error_text_separates
end AspisCampaign.RejectedClaimsWitness
end
