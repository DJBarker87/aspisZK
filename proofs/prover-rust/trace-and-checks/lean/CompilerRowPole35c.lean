import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
noncomputable section
namespace I3Pole35
open scoped BigOperators

/-! POLE CHECK (cref14, item 1; updated for the muted copy residual).
The emitted muted copy residual (`pair_forest_copy_terminal.rs`, `copy_residual`) is, per active row,
`(Dp * Dc) * (Dp * (h * Dc + Nc) - Dc * Np)` with `Dp = D0 * D1`, `Dc = D2 * D3`,
`Np = w0 * D1 + w1 * D0`, `Nc = w2 * D3 + w3 * D2`, and `D_k = chi - value_k`.
With the outer `(Dp * Dc)` muting factor, the residual vanishes identically at every pole (and
the old `residual_at_producer_pole` / `pole_counterexample_zmod7` theorems from the unmuted
residual are false and retired here). -/

variable {F : Type} [Field F]

/-- The emitted muted residual, transcribed from `copy_residual` (denominators are `chi - value`).
Definitionally equal to `I3.copyResidualFormula`. -/
def residual {R : Type} [CommRing R] (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 h : R) : R :=
  let d0 := chi - pv0; let d1 := chi - pv1; let d2 := chi - cv0; let d3 := chi - cv1
  let pd := d0 * d1; let cd := d2 * d3
  let pn := pw0 * d1 + pw1 * d0; let cn := cw0 * d3 + cw1 * d2
  (pd * cd) * (pd * (h * cd + cn) - cd * pn)

/-- AWAY FROM POLES the helper `Np/Dp - Nc/Dc` (the model's helper with every inverse genuine) makes the residual zero. -/
theorem residual_zero_off_poles (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 : F)
    (h0 : chi - pv0 ≠ 0) (h1 : chi - pv1 ≠ 0) (h2 : chi - cv0 ≠ 0) (h3 : chi - cv1 ≠ 0) :
    residual chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1
      ((pw0 / (chi - pv0) + pw1 / (chi - pv1)) - (cw0 / (chi - cv0) + cw1 / (chi - cv1))) = 0 := by
  unfold residual
  field_simp
  ring

/-- AT ANY POLE the muted residual vanishes for every helper value `h`. -/
theorem residual_zero_at_pole (chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 h : F)
    (hpole : chi = pv0 ∨ chi = pv1 ∨ chi = cv0 ∨ chi = cv1) :
    residual chi pv0 pv1 cv0 cv1 pw0 pw1 cw0 cw1 h = 0 := by
  rcases hpole with rfl | rfl | rfl | rfl <;> simp [residual]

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

#print axioms residual_zero_off_poles
#print axioms residual_zero_at_pole
#print axioms cube_sum_at_boolean_point
end I3Pole35
