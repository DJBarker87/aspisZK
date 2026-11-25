import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
noncomputable section
namespace I3Pole35
open scoped BigOperators

/-! POLE CHECK (cref14, item 1).  The emitted copy residual (pair_forest_copy_terminal.rs, `copy_residual`) is, per active row,
`Dp * (h * Dc + Nc) - Dc * Np` with Dp = D0 * D1 (producer denominators), Dc = D2 * D3, Np = w0 * D1 + w1 * D0,
Nc = w2 * D3 + w3 * D2 and D_k = chi - value_k.  The model's helper (TraceValidity.helperTermR / helperR) is the SUCCESSFUL
value `(chi - v)⁻¹ * w` with Lean's convention `0⁻¹ = 0`.  This module checks, over an arbitrary field, what the
residual is at a producer pole and what it is away from poles. -/

variable {F : Type} [Field F]

/-- the emitted residual, transcribed from `copy_residual` (denominators are chi - value). -/
def residual {R : Type} [CommRing R] (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 h : R) : R :=
  let d0 := chi - pv0; let d1 := chi - pv1; let d2 := chi - cv0; let d3 := chi - cv1
  let pd := d0 * d1; let cd := d2 * d3
  let pn := pw0 * d1 + pw1 * d0; let cn := cw0 * d3 + cw1 * d2
  pd * (h * cd + cn) - cd * pn

/-- AT A PRODUCER POLE the residual does not depend on the helper value h at all, and it is nonzero when the pole term has a
nonzero weight and the other denominators are nonzero.  So NO helper value (in particular not the model's 0-inverse value)
satisfies the emitted check: this is exactly the emitted refusal `ActivePole`. -/
theorem residual_at_producer_pole (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 : F)
    (hpole : chi = pv0) (hw : pw0 ≠ 0) (h1 : chi - pv1 ≠ 0) (h2 : chi - cv0 ≠ 0) (h3 : chi - cv1 ≠ 0) (h : F) :
    residual chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 h ≠ 0 := by
  subst hpole
  unfold residual
  simp only [sub_self, zero_mul, mul_zero, zero_sub, add_zero, mul_add, neg_eq_zero]
  intro hz
  have : (chi - cv0) * (chi - cv1) * (pw0 * (chi - pv1)) = 0 := by linear_combination -hz
  rcases mul_eq_zero.mp this with h' | h'
  · rcases mul_eq_zero.mp h' with h'' | h'' <;> contradiction
  · rcases mul_eq_zero.mp h' with h'' | h'' <;> contradiction

/-- AWAY FROM POLES the helper `Np/Dp - Nc/Dc` (the model's helper with every inverse genuine) makes the residual zero. -/
theorem residual_zero_off_poles (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 : F)
    (h0 : chi - pv0 ≠ 0) (h1 : chi - pv1 ≠ 0) (h2 : chi - cv0 ≠ 0) (h3 : chi - cv1 ≠ 0) :
    residual chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1
      ((pw0 / (chi - pv0) + pw1 / (chi - pv1)) - (cw0 / (chi - cv0) + cw1 / (chi - cv1))) = 0 := by
  unfold residual
  field_simp
  ring

/-- EXPLICIT COUNTEREXAMPLE over ZMod 7: chi = pv0 = 2, pw0 = 1, pv1 = 3, consumer values 4 and 5 with zero weights.
Every helper value h gives a nonzero residual (checked by `decide` over all seven values). -/
theorem pole_counterexample_zmod7 : ∀ h : ZMod 7,
    residual (2 : ZMod 7) 2 3 4 5 1 0 0 0 h ≠ 0 := by
  decide

/-- Boolean selection: at a Boolean zerocheck point the eq-weighted cube sum picks out the row value, so a row where the
residual is nonzero gives a nonzero sum.  (`eqw` is the multilinear equality polynomial.) -/
def eqw {n : ℕ} (z : Fin n → F) (x : Fin n → Bool) : F :=
  ∏ i, (if x i then z i else 1 - z i)

def boolPoint {n : ℕ} (r : Fin n → Bool) : Fin n → F := fun i => if r i then 1 else 0

theorem eqw_boolPoint {n : ℕ} (r x : Fin n → Bool) :
    eqw (boolPoint (F := F) r) x = if x = r then 1 else 0 := by
  unfold eqw boolPoint
  by_cases hx : x = r
  · subst hx
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    cases x i <;> simp
  · rw [if_neg hx]
    have : ∃ i, x i ≠ r i := by
      by_contra hc; push_neg at hc; exact hx (funext hc)
    obtain ⟨i, hi⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hxi : x i <;> cases hri : r i <;> simp_all

theorem cube_sum_at_boolean_point {n : ℕ} (res : (Fin n → Bool) → F) (r : Fin n → Bool) :
    ∑ x, eqw (boolPoint (F := F) r) x * res x = res r := by
  simp only [eqw_boolPoint]
  rw [Finset.sum_eq_single r]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ r) h

#print axioms residual_at_producer_pole
#print axioms residual_zero_off_poles
#print axioms pole_counterexample_zmod7
#print axioms cube_sum_at_boolean_point
end I3Pole35
