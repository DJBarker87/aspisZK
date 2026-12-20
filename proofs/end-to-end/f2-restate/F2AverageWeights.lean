import F2AverageProgram
import AspisRRRealSwap

/-! Partition by the first triggered history. Credit only the portion
of a reference trigger that the actual law reaches, retaining all aborts. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1 (Key)
open F2Morning (probeTapeLaw firstSaltCandidate uniform_exhaustion)
open AspisRR.RealHidden (mass_nonneg)
open AspisRR.RealSwap (mass_partition)
attribute [local irreducible] Finset.univ

theorem available_trigger (c : Key → Key) (k : Nat)
    (ok : (Fin k → Option Key) → Prop) :
    (probeTapeLaw k).mass (fun t =>
      (firstSaltCandidate c (List.ofFn t)).1 = .exhausted ∧ ok t) ≤ trigger c k :=
  (AspisRR.RealDelivered.mass_mono_support _ _ _ (fun _ _ h => h.1)).trans
    (le_of_eq (uniform_exhaustion c k))

private theorem scaled (z a t : ℚ) (hz : 0 ≤ z) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    let w := min a (z/t)
    0 ≤ w ∧ w ≤ a ∧ w*t ≤ z ∧ z - w*t = max 0 (z-a*t) := by
  intro w
  refine ⟨le_min ha (div_nonneg hz ht),min_le_left _ _,?_⟩
  rcases ht.eq_or_lt with e | hp
  · subst t
    simp [hz]
  by_cases h : a ≤ z/t
  · have he : w = a := min_eq_left h
    have hle := (le_div_iff₀ hp).mp h
    rw [he,max_eq_right (sub_nonneg.mpr hle)]
    exact ⟨hle,rfl⟩
  · have he : w = z/t := min_eq_right (le_of_not_ge h)
    have hle := (div_le_iff₀ hp).mp (le_of_not_ge h)
    rw [he,div_mul_cancel₀ _ hp.ne',max_eq_left (sub_nonpos.mpr hle),sub_self]
    exact ⟨le_rfl,rfl⟩

/-- A concrete choice of weights for draw_witness_or_long. The two
remaining positive parts are discrepancies of actual subprobabilities.
The law need not assign positive probability to a given history. -/
theorem first_history_weights {H Ω : Type} [DecidableEq H] (L : Law Ω)
    (history : Ω → H) (Z F : Ω → Prop) (reach : H → ℚ) (c : H → Key → Key)
    (k n : Nat) :
    let S := (L.weights.map fun y => history y.1).toFinset
    let z := fun h => L.mass (fun a => Z a ∧ history a = h)
    let d := fun h => L.mass (fun a => (Z a ∧ F a) ∧ history a = h)
    let w := fun h => min (reach h) (z h / trigger (c h) k)
    let p := fun h => (uniformLaw (Fin n → Key)).mass (distinctCollision (c h))
    (∀ h ∈ S, 0 ≤ reach h) → (∑ h ∈ S, reach h) ≤ 2^21 →
    (∀ h ∈ S, 0 ≤ w h) ∧ (∑ h ∈ S, w h) ≤ 2^21 ∧
    excess L Z (∑ h ∈ S, w h * trigger (c h) k) ≤
      ∑ h ∈ S, max 0 (z h - reach h * trigger (c h) k) ∧
    deficit L Z F (∑ h ∈ S, w h * batchHit (c h) k n) ≤
      ∑ h ∈ S, max 0 (z h * p h - d h) := by
  intro S z d w p hr hs
  have h (i : H) (hi : i ∈ S) :=
    scaled (z i) (reach i) (trigger (c i) k) (mass_nonneg _ _) (hr i hi)
      (pow_nonneg (mass_nonneg _ _) k)
  refine ⟨fun i hi => (h i hi).1, (Finset.sum_le_sum
    (fun i hi => (h i hi).2.1)).trans hs, ?_, ?_⟩
  · unfold excess
    refine max_le (Finset.sum_nonneg (fun _ _ => le_max_left _ _)) ?_
    rw [mass_partition L history Z, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i hi => (h i hi).2.2.2.le)
  · unfold deficit
    refine max_le (Finset.sum_nonneg (fun _ _ => le_max_left _ _)) ?_
    rw [mass_partition L history (fun a => Z a ∧ F a), ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    unfold batchHit
    rw [← mul_assoc]
    exact (sub_le_sub (mul_le_mul_of_nonneg_right (h i hi).2.2.1 (mass_nonneg _ _)) (le_refl (d i))).trans (le_max_right _ _)

#print axioms available_trigger
#print axioms first_history_weights
end AspisE2E.F2Average
