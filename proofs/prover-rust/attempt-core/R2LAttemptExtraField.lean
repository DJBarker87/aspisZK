import R2LAttemptExtraRowLoops
import R2LAttemptGuardField
import ClientM31InverseRefine

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Literal emitted normalization, interpreted as a field operation. These
canonicality premises are reached-data obligations, not inferred from a payment's
compilation or hidden inside a success assumption. -/
theorem extra_mask_normalize_row_field (platform : I1.PlatformWord64)
    (column : Array aspis_core.field.M31 5#usize) (inverse : aspis_core.field.M31)
    (p : Usize)
    (canonical : ∀ j, j < 5 → CanonM31 column[j]!) (ci : CanonM31 inverse) :
    ∃ out, prover.extra_mask_normalize_row column inverse p = ok out ∧
      ∀ j, j < 5 → CanonM31 out[j]! ∧
        absM31 out[j]! = if p.val ≤ j
          then absM31 column[j]! * absM31 inverse else absM31 column[j]! := by
  obtain ⟨out, hout, post⟩ := extra_mask_normalize_row_readback platform column inverse p
  refine ⟨out, hout, ?_⟩
  intro j hj
  rw [post j hj]
  by_cases inside : p.val ≤ j
  · simp only [inside, ite_true]
    exact guard_product_word_field _ _ (canonical j hj) ci
  · simp only [inside, ite_false]
    exact ⟨canonical j hj, True.intro⟩

/-- Literal emitted elimination is a field-linear row operation on canonical
inputs. Pivot/scalar canonicality remains explicit reached-data evidence. -/
theorem extra_mask_eliminate_row_field (platform : I1.PlatformWord64)
    (column pivot : Array aspis_core.field.M31 5#usize) (factor : aspis_core.field.M31)
    (p : Usize)
    (cc : ∀ j, j < 5 → CanonM31 column[j]!)
    (cp : ∀ j, j < 5 → CanonM31 pivot[j]!) (cf : CanonM31 factor) :
    ∃ out, prover.extra_mask_eliminate_row column pivot factor p = ok out ∧
      ∀ j, j < 5 → CanonM31 out[j]! ∧
        absM31 out[j]! = if p.val ≤ j
          then absM31 column[j]! - absM31 factor * absM31 pivot[j]!
          else absM31 column[j]! := by
  obtain ⟨out, hout, post⟩ := extra_mask_eliminate_row_readback platform column pivot factor p
  refine ⟨out, hout, ?_⟩
  intro j hj
  have reading := post j hj
  by_cases inside : p.val ≤ j
  · have eqword : out[j]! = guardDifferenceWord column[j]! (guardProductWord factor pivot[j]!) :=
      reading.trans (if_pos inside)
    have word := guard_eliminate_word_field column[j]! factor pivot[j]! (cc j hj) cf (cp j hj)
    exact ⟨Eq.mpr (congrArg CanonM31 eqword) word.1,
      (congrArg absM31 eqword).trans (word.2.trans (if_pos inside).symm)⟩
  · have eqword : out[j]! = column[j]! := reading.trans (if_neg inside)
    exact ⟨Eq.mpr (congrArg CanonM31 eqword) (cc j hj),
      (congrArg absM31 eqword).trans (if_neg inside).symm⟩

/-- Canonical representative of a model base-field value. -/
def guardFieldWord (z : M31Exact) : U32 :=
  U32.ofNatCore z.val (by
    have h := ZMod.val_lt z
    change z.val < 2147483647 at h
    change z.val < 4294967296
    omega)

theorem guard_field_word_canonical (z : M31Exact) : CanonM31 (guardFieldWord z) := by
  exact ZMod.val_lt z

theorem guard_field_word_abs (z : M31Exact) : absM31 (guardFieldWord z) = z := by
  simpa only [guardFieldWord, absM31, U32.ofNatCore_val_eq] using ZMod.natCast_zmod_val z

/-- Partial inverse model: the source assertion failure at raw zero is retained. -/
def extraPivotInverseModel (x : U32) : Result U32 :=
  if x = aspis_core.field.M31.ZERO then fail .assertionFailure
  else ok (guardFieldWord (absM31 x)⁻¹)

/-- Every canonical input, including zero. No inverse-at-zero field rewrite. -/
theorem extra_pivot_inverse_word (x : U32) (hx : CanonM31 x) :
    aspis_core.field.M31.inv x = extraPivotInverseModel x := by
  by_cases hz : x = aspis_core.field.M31.ZERO
  · rw [hz, m31_inv_zero_fails]
    simp only [extraPivotInverseModel, hz, ite_true]
  · have hn : absM31 x ≠ 0 := by
      intro he
      exact hz (absM31_injective_on x _ hx m31_zero_canon (he.trans absM31_zero.symm))
    obtain ⟨z, hzout, cz, ez⟩ := m31_inv_refines x hx hn
    have eq : z = guardFieldWord (absM31 x)⁻¹ :=
      absM31_injective_on z _ cz (guard_field_word_canonical _) (ez.trans (guard_field_word_abs _).symm)
    simpa only [extraPivotInverseModel, hz, ite_false, eq] using hzout

/-- Full inverse-wrapper result for every index on a canonical row. Invalid
indices fail before inversion; zero panics; nonzero returns the canonical inverse.
Canonicality is a reached-data obligation, not derived from CompileReturn32. -/
theorem extra_mask_pivot_inverse_spec
    (row : Array aspis_core.field.M31 5#usize) (col : Usize)
    (canonical : ∀ j : Nat, j < 5 → CanonM31 row[j]!) :
    prover.extra_mask_pivot_inverse row col =
      if col.val < 5 then extraPivotInverseModel row[col.val]!
      else fail .arrayOutOfBounds := by
  unfold prover.extra_mask_pivot_inverse
  by_cases hc : col.val < 5
  · rw [I2.idx_ok29 row col hc, bind_ok]
    simpa only [hc, ite_true] using extra_pivot_inverse_word row[col.val]! (canonical _ hc)
  · rw [guard_index_invalid row col (by change 5 ≤ col.val; omega), bind_fail]
    simp only [hc, ite_false]

/-- The exact reached nonzero guard suffices for success, explicitly retaining
canonicality. This is not a theorem that arbitrary matrices reach that guard. -/
theorem extra_mask_pivot_inverse_nonzero
    (row : Array aspis_core.field.M31 5#usize) (col : Usize)
    (hc : col.val < 5) (canonical : CanonM31 row[col.val]!)
    (nonzero : row[col.val]! ≠ aspis_core.field.M31.ZERO) :
    ∃ inverse, prover.extra_mask_pivot_inverse row col = ok inverse ∧
      CanonM31 inverse ∧ absM31 inverse = (absM31 row[col.val]!)⁻¹ := by
  refine ⟨guardFieldWord (absM31 row[col.val]!)⁻¹, ?_, guard_field_word_canonical _, guard_field_word_abs _⟩
  unfold prover.extra_mask_pivot_inverse
  rw [I2.idx_ok29 row col hc, bind_ok, extra_pivot_inverse_word _ canonical]
  simp only [extraPivotInverseModel, nonzero, ite_false]

#print axioms extra_mask_normalize_row_field
#print axioms extra_mask_eliminate_row_field
#print axioms guard_field_word_canonical
#print axioms guard_field_word_abs
#print axioms extra_pivot_inverse_word
#print axioms extra_mask_pivot_inverse_spec
#print axioms extra_mask_pivot_inverse_nonzero
end PTOP.R2L
end
