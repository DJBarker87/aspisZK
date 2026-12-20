import P5.Screen

noncomputable section
namespace V2.ZK.Honest
open PMF V2.Sound.RO
open scoped Classical

variable {A K L H E : Type} [Fintype A] [Field K] [Field L] [Field H]
  [Fintype K] [Algebra L H] [FiniteDimensional L H] {m : Finset L}
  (p : PMF A) (draw : A → Tape K L m)

local notation "a₀" => (V2.Sound.atom : ℝ)
local notation "c₀" => (V2.Sound.accepted : ℝ)
local notation "p₀" => (V2.Sound.base : ℝ)
local notation "b₀" => (Rate.density : ℝ)

/-- Separate coordinate laws and the algebraic implication from
nonvanishing to ranks. No rate of rank failure is supplied. -/
structure Certificate (E H : Type) [Field H] [Algebra L H] where
  lines : Screen p K E 21 128520 (1/(2097152-20))
  trace : Screen p K E 65 15870 (b₀/p₀)
  helper : Screen p L E 18 47770 c₀
  mask : Screen p L E 18 70386 c₀
  vectors : Helpers p L a₀
  circle : chance p (fun i => (draw i).circle = none) ≤ (Rate.circle : ℝ)
  scan : chance p (fun i => (draw i).scan = none) ≤ (Rate.scan : ℝ)
  minors : ∀ i, (draw i).circle ≠ none → (draw i).scan ≠ none →
    ¬Screen.fails p lines i → ¬Screen.fails p trace i → ¬Screen.fails p helper i →
    ¬Screen.fails p mask i → ¬Helpers.singular p vectors i → Minors (draw i) H

variable (c : Certificate p draw E H)

def missed (i : A) := guard draw i ≠ .inr (some i)

include c in
theorem missing : chance p (missed draw) ≤ (Rate.failure : ℝ) := by
  have ha : 0 ≤ a₀ := by exact_mod_cast V2.Sound.atom_nonneg
  have hc : 0 ≤ c₀ := by exact_mod_cast V2.Sound.accepted_bound.1
  have hb : (0:ℝ) < p₀ := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ) < 200) V2.Sound.base_lower
  have hd : 0 ≤ b₀ := by
    unfold Rate.density
    push_cast
    positivity
  let e := fun i => Screen.fails p c.lines i ∨ Screen.fails p c.trace i ∨
    Screen.fails p c.helper i ∨ Screen.fails p c.mask i ∨ Helpers.singular p c.vectors i
  have union : chance p e ≤ (Rate.delta : ℝ) := by
    have x := subdivide p (bad := fun i => Screen.fails p c.mask i ∨
      Helpers.singular p c.vectors i) (fun _ h => h) (roots p c.mask hc) (determinant p c.vectors)
    have y := subdivide p (bad := fun i => Screen.fails p c.helper i ∨
      Screen.fails p c.mask i ∨ Helpers.singular p c.vectors i)
      (fun _ h => h) (roots p c.helper hc) x
    have z := subdivide p (bad := fun i => Screen.fails p c.trace i ∨
      Screen.fails p c.helper i ∨ Screen.fails p c.mask i ∨ Helpers.singular p c.vectors i)
      (fun _ h => h) (roots p c.trace (div_nonneg hd hb.le)) y
    apply le_trans (subdivide p (bad := e) (fun _ h => h) (roots p c.lines (by norm_num)) z)
    unfold Rate.delta Rate.line Rate.trace
    push_cast
    exact le_of_eq (by ring)
  have other := subdivide p (bad := fun i => (draw i).circle = none ∨ (draw i).scan = none)
    (fun _ h => h) c.circle c.scan
  unfold Rate.failure
  push_cast
  rw [add_assoc]
  refine subdivide p ?_ union other
  intro i hi
  by_contra hn
  unfold e at hn
  push Not at hn
  obtain ⟨⟨a,b,d,f,g⟩,h1,h2⟩ := hn
  exact hi ((publishes draw i i).mpr
    ⟨ready_of_minors _ (c.minors i h1 h2 a b d f g),rfl⟩)

include c in
theorem publication :
    9387089/10000000 < chance p (fun i => guard draw i = .inr (some i)) ∧
    (∃ i ∈ p.support, (draw i).ready) ∧
    yes (retry p (guard draw) (fun _ t => PMF.pure t.isNone) 8 []) < 1992/10^13 := by
  have upper : chance p (missed draw) < 612911/10000000 :=
    (missing p draw c).trans_lt (by
      have h := (Rat.cast_lt (K := ℝ)).mpr Rate.upper
      push_cast at h
      exact h)
  have complement : chance p (fun i => guard draw i = .inr (some i)) +
      chance p (missed draw) = 1 := by
    unfold chance avg missed
    rw [← Finset.sum_add_distrib,← mass p]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : guard draw i = .inr (some i) <;> simp [he,mass]
  have high : 9387089/10000000 < chance p (fun i => guard draw i = .inr (some i)) :=
    by linarith only [complement,upper]
  refine ⟨high,?_,?_⟩
  · by_contra hn
    push Not at hn
    have zero : chance p (fun i => guard draw i = .inr (some i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      dsimp only
      split
      · rename_i h
        have hz : p i = 0 := Classical.byContradiction fun nz =>
          hn i nz ((publishes draw i i).mp h).1
        simp [hz]
      · simp
    linarith only [zero,high]
  · rw [exhaustion]
    have r : rejectRate p (guard draw) ≤ chance p (missed draw) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      unfold missed
      dsimp only
      cases guard draw i <;> simp
      split <;> norm_num
    have nn : 0 ≤ rejectRate p (guard draw) := by
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg ENNReal.toReal_nonneg
      dsimp only
      split <;> norm_num
    exact (pow_le_pow_left₀ nn (r.trans upper.le) 8).trans_lt (by
      have h := (Rat.cast_lt (K := ℝ)).mpr Rate.eight
      push_cast at h
      exact h)

#print axioms missing
#print axioms publication
end V2.ZK.Honest
