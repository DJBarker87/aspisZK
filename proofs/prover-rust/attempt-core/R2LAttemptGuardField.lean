import R2LAttemptGuardLoops
import R2LAttemptGuardReduce
import ClientM31Refine

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Existing field supplier, keeping both canonical-input hypotheses explicit. -/
theorem guard_product_word_field (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    CanonM31 (guardProductWord a b) ∧
      absM31 (guardProductWord a b) = absM31 a * absM31 b := by
  obtain ⟨z, hz, hc, he⟩ := m31_mul_refines a b ha hb
  have eq : z = guardProductWord a b := Result.ok_injective
    (hz.symm.trans (guard_product_word_spec a b))
  rw [← eq]
  exact ⟨hc, he⟩

theorem guard_difference_word_field (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    CanonM31 (guardDifferenceWord a b) ∧
      absM31 (guardDifferenceWord a b) = absM31 a - absM31 b := by
  obtain ⟨z, hz, hc, he⟩ := m31_sub_refines a b ha hb
  have eq : z = guardDifferenceWord a b := Result.ok_injective
    (hz.symm.trans (guard_difference_word_spec a b))
  rw [← eq]
  exact ⟨hc, he⟩

/-- Literal emitted normalization, interpreted as a field operation. These
canonicality premises are reached-data obligations, not inferred from a payment's
compilation or hidden inside a success assumption. -/
theorem guard_normalize_column_field (platform : I1.PlatformWord64)
    (column : Array aspis_core.field.M31 112#usize) (inverse : aspis_core.field.M31)
    (p n : Usize) (bound : n.val ≤ 112)
    (canonical : ∀ j, j < 112 → CanonM31 column[j]!) (ci : CanonM31 inverse) :
    ∃ out, prover.guard_normalize_column column inverse p n = ok out ∧
      ∀ j, j < 112 → CanonM31 out[j]! ∧
        absM31 out[j]! = if p.val ≤ j ∧ j < n.val
          then absM31 column[j]! * absM31 inverse else absM31 column[j]! := by
  obtain ⟨out, hout, post⟩ := guard_normalize_column_readback platform column inverse p n bound
  refine ⟨out, hout, ?_⟩
  intro j hj
  rw [post j hj]
  by_cases inside : p.val ≤ j ∧ j < n.val
  · simp only [inside, ite_true]
    exact guard_product_word_field _ _ (canonical j hj) ci
  · simp only [inside, ite_false]
    exact ⟨canonical j hj, True.intro⟩

/-- Pure word-level elimination, isolated before array-coordinate transport. -/
theorem guard_eliminate_word_field (a factor pivot : U32)
    (ca : CanonM31 a) (cf : CanonM31 factor) (cp : CanonM31 pivot) :
    CanonM31 (guardDifferenceWord a (guardProductWord factor pivot)) ∧
      absM31 (guardDifferenceWord a (guardProductWord factor pivot)) =
        absM31 a - absM31 factor * absM31 pivot := by
  have product := guard_product_word_field factor pivot cf cp
  have difference := guard_difference_word_field a (guardProductWord factor pivot) ca product.1
  exact ⟨difference.1, difference.2.trans (congrArg (fun x => absM31 a - x) product.2)⟩

/-- Literal emitted elimination is a field-linear row operation on canonical
inputs. Pivot/scalar canonicality remains explicit reached-data evidence. -/
theorem guard_reduce_column_field (platform : I1.PlatformWord64)
    (column pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31)
    (p n : Usize) (bound : n.val ≤ 112)
    (cc : ∀ j, j < 112 → CanonM31 column[j]!)
    (cp : ∀ j, j < 112 → CanonM31 pivot[j]!) (cf : CanonM31 factor) :
    ∃ out, prover.guard_reduce_column column pivot factor p n = ok out ∧
      ∀ j, j < 112 → CanonM31 out[j]! ∧
        absM31 out[j]! = if p.val ≤ j ∧ j < n.val
          then absM31 column[j]! - absM31 factor * absM31 pivot[j]!
          else absM31 column[j]! := by
  obtain ⟨out, hout, post⟩ := guard_reduce_column_readback platform column pivot factor p n bound
  refine ⟨out, hout, ?_⟩
  intro j hj
  have reading := post j hj
  by_cases inside : p.val ≤ j ∧ j < n.val
  · have eqword : out[j]! = guardDifferenceWord column[j]! (guardProductWord factor pivot[j]!) :=
      reading.trans (if_pos inside)
    have word := guard_eliminate_word_field column[j]! factor pivot[j]! (cc j hj) cf (cp j hj)
    exact ⟨Eq.mpr (congrArg CanonM31 eqword) word.1,
      (congrArg absM31 eqword).trans (word.2.trans (if_pos inside).symm)⟩
  · have eqword : out[j]! = column[j]! := reading.trans (if_neg inside)
    exact ⟨Eq.mpr (congrArg CanonM31 eqword) (cc j hj),
      (congrArg absM31 eqword).trans (if_neg inside).symm⟩

#print axioms guard_eliminate_word_field
#print axioms guard_reduce_column_field
#print axioms guard_product_word_field
#print axioms guard_difference_word_field
#print axioms guard_normalize_column_field
end PTOP.R2L
end
