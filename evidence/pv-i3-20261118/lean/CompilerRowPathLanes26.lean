import CompilerRowSchedulePacked26
import CompilerRowPathBank26
import I3PathPacked
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Cells of the path blocks that the path lanes read: the level row (lanes 0..8) and the next row (lanes 0..15)
of each of the 24 levels. -/
def UsedPathCell26 (i r : Nat) : Prop :=
  i < 16 ∧ 912 ≤ r ∧ r < 1008 ∧
    (((r - 912) % 16 = 1 ∨ (r - 912) % 16 = 5 ∨ (r - 912) % 16 = 9 ∨ (r - 912) % 16 = 13) ∧ i ≤ 8 ∨
     ((r - 912) % 16 = 2 ∨ (r - 912) % 16 = 6 ∨ (r - 912) % 16 = 10 ∨ (r - 912) % 16 = 14))

/-- Per-execution antecedent: the oracle's columns equal the lifted compiler bank cells at the used path cells
(derived like `ColumnsAgreePoseidon25` from the masking frame; the path layout loop is not yet discharged). -/
def ColumnsAgreePath26 (columns : QColumns) (c : I1.Compilation) : Prop :=
  ∀ i r, UsedPathCell26 i r → colCell23 columns i r = baseToQ (absM31 (I2.bankWord9 c i r))

theorem pathPrefix_zero26 (s bit : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hA : (s * (bit * (bit - 1))).eval x = 0)
    (hL : ∀ k, k < 8 → (pathLeftPolynomial s bit p ps k).eval x = 0)
    (hR : ∀ k, k < 8 → (pathRightPolynomial s bit p ps k).eval x = 0) :
    ∀ m, m ≤ 8 → ∀ j, (pathPrefixPolynomial s bit p ps m j).eval x = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ j
    simp only [pathPrefixPolynomial, updatePolynomial]
    split_ifs
    · exact hA
    · simp
  | succ m ih =>
    intro hm j
    rw [pathPrefixPolynomial_succ]
    simp only [updatePolynomial]
    split_ifs
    · exact hR m (by omega)
    · exact hL m (by omega)
    · exact ih (by omega) j

theorem pathSelector_eval26 (high low : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0) :
    (pathSelectorPolynomial high low).eval x =
      if (57 ≤ n ∧ n < 63) ∧ (t = 1 ∨ t = 5 ∨ t = 9 ∨ t = 13) then 1 else 0 := by
  unfold pathSelectorPolynomial
  rw [Polynomial.eval_mul, highRange_eval26 high x n hh 57 6 (by omega)]
  simp only [Polynomial.eval_add, hl 1 (by omega), hl 5 (by omega), hl 9 (by omega), hl 13 (by omega)]
  by_cases hn : 57 ≤ n ∧ n < 63
  · have hn6 : 57 ≤ n ∧ n < 57 + 6 := by omega
    rw [if_pos hn6]
    rcases (by omega : t = 1 ∨ t = 5 ∨ t = 9 ∨ t = 13 ∨ (t ≠ 1 ∧ t ≠ 5 ∧ t ≠ 9 ∧ t ≠ 13)) with h | h | h | h | ⟨h1, h2, h3, h4⟩
    · subst h; simp [hn]
    · subst h; simp [hn]
    · subst h; simp [hn]
    · subst h; simp [hn]
    · simp [hn, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, h1, h2, h3, h4]
  · have hn6 : ¬ (57 ≤ n ∧ n < 57 + 6) := by omega
    rw [if_neg hn6]
    simp [hn]


/-- Abstract path summand: if on the selected rows the bit cell is Boolean and the next row's lanes carry the
ordered pair, every lane of the packed path summand vanishes. -/
theorem path_lanes_zero26 (high low p ps : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Zc Zn : Nat → QM31Exact) (hp : ∀ i, i < 9 → (p i).eval x = Zc i) (hps : ∀ i, i < 16 → (ps i).eval x = Zn i)
    (fo : (57 ≤ n ∧ n < 63) → (t = 1 ∨ t = 5 ∨ t = 9 ∨ t = 13) →
      (Zc 0 = 0 ∧ ∀ k, k < 8 → Zn k = Zc (1 + k)) ∨ (Zc 0 = 1 ∧ ∀ k, k < 8 → Zn (8 + k) = Zc (1 + k))) (j : Nat) :
    (pathPackedPolynomial high low p ps (fun _ => 0) j).eval x = 0 := by
  have hs := pathSelector_eval26 high low x n t hh hl
  unfold pathPackedPolynomial
  refine preweighted_zero26 _ _ x 32 17 (fun _ => by simp) (fun j' hj' => ?_) j
  by_cases hc : (57 ≤ n ∧ n < 63) ∧ (t = 1 ∨ t = 5 ∨ t = 9 ∨ t = 13)
  · rcases fo hc.1 hc.2 with ⟨hb, hk⟩ | ⟨hb, hk⟩
    · refine pathPrefix_zero26 _ _ p ps x ?_ ?_ ?_ 8 le_rfl j'
      · simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, hs, if_pos hc, hp 0 (by omega), hb]
        simp
      · intro k hk8
        simp only [pathLeftPolynomial, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, hs, if_pos hc,
          hp 0 (by omega), hp (1 + k) (by omega), hps k (by omega), hb, hk k hk8]
        simp
      · intro k hk8
        simp only [pathRightPolynomial, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, hs, if_pos hc,
          hp 0 (by omega), hb]
        simp
    · refine pathPrefix_zero26 _ _ p ps x ?_ ?_ ?_ 8 le_rfl j'
      · simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, hs, if_pos hc, hp 0 (by omega), hb]
        simp
      · intro k hk8
        simp only [pathLeftPolynomial, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, hs, if_pos hc,
          hp 0 (by omega), hb]
        simp
      · intro k hk8
        simp only [pathRightPolynomial, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, hs, if_pos hc,
          hp 0 (by omega), hp (1 + k) (by omega), hps (8 + k) (by omega), hb, hk k hk8]
        simp
  · refine pathPrefix_zero26 _ _ p ps x ?_ ?_ ?_ 8 le_rfl j'
    · simp [hs, hc]
    · intro k hk8
      simp [pathLeftPolynomial, hs, hc]
    · intro k hk8
      simp [pathRightPolynomial, hs, hc]

end I3
