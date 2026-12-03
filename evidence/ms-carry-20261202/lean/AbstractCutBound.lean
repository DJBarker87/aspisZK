import ProgramFiniteBounds

/-! Pure probability core of item 5 at one cut, with no Aspis object.
Tables h are averaged uniformly; real coins r and simulator coins σ are drawn
from the same wallet law; the public tape t from its own law. On tables that
are not reached-and-allowed the two actual experiments coincide and both
analytic values vanish; on the other tables the actual values equal the
analytic ones off the named bad events, and the analytic simulator value is
the tape average of the actual simulated continuation whenever the store
relation `same` holds (its failure is itself a bad event). The conclusion is
the analytic comparison plus the bad-event masses, real once and simulated
twice. Nothing is conditioned on survivors. -/
noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.FiniteLaw
open HonestCall PTOP.PrivacyGame PTOP.PrivacyGame.Chain
set_option autoImplicit false

theorem expectation_add {T : Type} (L : Law T) (f g : T → ℚ) :
    expectation L (fun t => f t + g t) = expectation L f + expectation L g := listExpect_add _ _ _

theorem expectation_smul {T : Type} (L : Law T) (a : ℚ) (f : T → ℚ) :
    expectation L (fun t => a * f t) = a * expectation L f := listExpect_mul _ _ _

theorem expectation_sub {T : Type} (L : Law T) (f g : T → ℚ) :
    expectation L (fun t => f t - g t) = expectation L f - expectation L g := by
  have h := expectation_add L f (fun t => (-1) * g t)
  rw [expectation_smul] at h
  have e : (fun t => f t - g t) = (fun t => f t + (-1) * g t) := by funext t; ring
  rw [e, h]; ring

theorem expectation_abs_le {T : Type} (L : Law T) (f g : T → ℚ) (h : ∀ t, |f t| ≤ g t) :
    |expectation L f| ≤ expectation L g := by
  have up := expectation_mono L f g (fun t => (abs_le.mp (h t)).2)
  have lo := expectation_mono L (fun t => (-1) * g t) f (fun t => by linarith [(abs_le.mp (h t)).1])
  rw [expectation_smul] at lo
  exact abs_le.mpr ⟨by linarith, up⟩

theorem expectation_nonneg {T : Type} (L : Law T) (f : T → ℚ) (h : ∀ t, 0 ≤ f t) :
    0 ≤ expectation L f := by
  simpa only [expectation_const] using expectation_mono L (fun _ => (0 : ℚ)) f h

/-- A finite law's expectation is the weighted sum of its point masses. -/
theorem expectation_points {W : Type} [Fintype W] (L : Law W) (f : W → ℚ) :
    expectation L f = ∑ w, L.mass (· = w) * f w := by
  have core : ∀ xs : List (W × ℚ), listExpect xs f =
      ∑ w, (xs.map fun z => @ite ℚ (z.1 = w) (Classical.propDecidable _) z.2 0).sum * f w := by
    intro xs
    induction xs with
    | nil => simp [listExpect]
    | cons z zs ih =>
      have hz : ∑ w, (@ite ℚ (z.1 = w) (Classical.propDecidable _) z.2 0) * f w = z.2 * f z.1 := by
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp
      simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp only [add_mul, Finset.sum_add_distrib, hz]
  exact core L.weights

def E3 {W Tp : Type} (wallet : Law W) (tape : Law Tp) (f : W → W → Tp → ℚ) : ℚ :=
  expectation wallet (fun r => expectation wallet (fun σ => expectation tape (fun t => f r σ t)))

theorem E3_sub {W Tp : Type} (wallet : Law W) (tape : Law Tp) (f g : W → W → Tp → ℚ) :
    E3 wallet tape (fun r σ t => f r σ t - g r σ t) = E3 wallet tape f - E3 wallet tape g := by
  unfold E3
  simp only [expectation_sub]

theorem E3_abs_le {W Tp : Type} (wallet : Law W) (tape : Law Tp) (f g : W → W → Tp → ℚ)
    (h : ∀ r σ t, |f r σ t| ≤ g r σ t) : |E3 wallet tape f| ≤ E3 wallet tape g := by
  unfold E3
  apply expectation_abs_le
  intro r
  apply le_trans (expectation_abs_le wallet _ (fun σ => |expectation tape (fun t => f r σ t)|) (fun _ => le_refl _))
  apply expectation_mono
  intro σ
  exact expectation_abs_le tape _ _ (h r σ)

theorem E3_nonneg {W Tp : Type} (wallet : Law W) (tape : Law Tp) (f : W → W → Tp → ℚ)
    (h : ∀ r σ t, 0 ≤ f r σ t) : 0 ≤ E3 wallet tape f := by
  unfold E3
  exact expectation_nonneg _ _ (fun r => expectation_nonneg _ _ (fun σ => expectation_nonneg _ _ (h r σ)))

theorem E3_real {W Tp : Type} (wallet : Law W) (tape : Law Tp) (c : W → ℚ) :
    E3 wallet tape (fun r _ _ => c r) = expectation wallet c := by
  unfold E3
  simp only [expectation_const]

theorem E3_sim {W Tp : Type} (wallet : Law W) (tape : Law Tp) (c : W → ℚ) :
    E3 wallet tape (fun _ σ _ => c σ) = expectation wallet c := by
  unfold E3
  simp only [expectation_const]

theorem average_abs_le {X : Type} [Fintype X] (f g : X → ℚ) (h : ∀ x, |f x| ≤ g x) :
    |average f| ≤ average g := by
  unfold average
  rw [abs_div, abs_of_nonneg (show (0 : ℚ) ≤ Fintype.card X from Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => h x))

theorem average_sub {X : Type} [Fintype X] (f g : X → ℚ) :
    average (fun x => f x - g x) = average f - average g := by
  unfold average
  rw [Finset.sum_sub_distrib, sub_div]

theorem average_add {X : Type} [Fintype X] (f g : X → ℚ) :
    average (fun x => f x + g x) = average f + average g := by
  unfold average
  rw [Finset.sum_add_distrib, add_div]

theorem average_smul {X : Type} [Fintype X] (a : ℚ) (f : X → ℚ) :
    average (fun x => a * f x) = a * average f := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

theorem abstract_cut {T W Tp : Type} [Fintype T] [Fintype W]
    (wallet : Law W) (tape : Law Tp)
    (R S : T → W → W → Tp → ℚ) (N K : T → W → ℚ) (J : T → W → Tp → ℚ)
    (ra : T → Prop) (bR bS : T → W → W → Tp → Prop) (same : T → W → Prop) (L : ℚ)
    (hR : ∀ h r σ t, 0 ≤ R h r σ t ∧ R h r σ t ≤ 1) (hS : ∀ h r σ t, 0 ≤ S h r σ t ∧ S h r σ t ≤ 1)
    (hN : ∀ h r, 0 ≤ N h r ∧ N h r ≤ 1) (hK : ∀ h σ, 0 ≤ K h σ ∧ K h σ ≤ 1)
    (hJ : ∀ h σ t, 0 ≤ J h σ t ∧ J h σ t ≤ 1)
    (nonRA : ∀ h, ¬ ra h → (∀ r σ t, R h r σ t = S h r σ t) ∧ (∀ r, N h r = 0) ∧ (∀ σ, K h σ = 0))
    (realEq : ∀ h, ra h → ∀ r σ t, ¬ bR h r σ t → R h r σ t = N h r)
    (simEq : ∀ h, ra h → ∀ r σ t, ¬ bS h r σ t → S h r σ t = J h σ t)
    (kernel : ∀ h, ra h → ∀ σ, same h σ → K h σ = expectation tape (J h σ))
    (sameBad : ∀ h r σ t, ¬ same h σ → bS h r σ t)
    (comparison : |average (fun h => ∑ r, wallet.mass (· = r) * N h r) -
      average (fun h => ∑ σ, wallet.mass (· = σ) * K h σ)| ≤ L) :
    |average (fun h => E3 wallet tape (R h)) - average (fun h => E3 wallet tape (S h))| ≤
      L + average (fun h => E3 wallet tape (fun r σ t => if bR h r σ t then 1 else 0)) +
        2 * average (fun h => E3 wallet tape (fun r σ t => if bS h r σ t then 1 else 0)) := by
  set eR := fun h => E3 wallet tape (fun r σ t => if bR h r σ t then 1 else 0) with heR
  set eS := fun h => E3 wallet tape (fun r σ t => if bS h r σ t then 1 else 0) with heS
  have per : ∀ h, |(E3 wallet tape (R h) - E3 wallet tape (S h)) -
      ((∑ r, wallet.mass (· = r) * N h r) - (∑ σ, wallet.mass (· = σ) * K h σ))| ≤ eR h + 2 * eS h := by
    intro h
    have eRn : 0 ≤ eR h := E3_nonneg _ _ _ (fun r σ t => by split <;> norm_num)
    have eSn : 0 ≤ eS h := E3_nonneg _ _ _ (fun r σ t => by split <;> norm_num)
    rw [← expectation_points, ← expectation_points]
    by_cases hra : ra h
    · -- real side
      have realB : |E3 wallet tape (R h) - expectation wallet (N h)| ≤ eR h := by
        rw [← E3_real wallet tape (N h), ← E3_sub]
        apply E3_abs_le
        intro r σ t
        by_cases hb : bR h r σ t
        · simp only [hb, if_true]
          have := hR h r σ t; have := hN h r
          rw [abs_le]; constructor <;> linarith
        · simp only [hb, if_false, realEq h hra r σ t hb, sub_self, abs_zero, le_refl]
      -- simulated side, step one: off-bad equality with the joint continuation
      have simB1 : |E3 wallet tape (S h) - E3 wallet tape (fun _ σ t => J h σ t)| ≤ eS h := by
        rw [← E3_sub]
        apply E3_abs_le
        intro r σ t
        by_cases hb : bS h r σ t
        · simp only [hb, if_true]
          have := hS h r σ t; have := hJ h σ t
          rw [abs_le]; constructor <;> linarith
        · simp only [hb, if_false, simEq h hra r σ t hb, sub_self, abs_zero, le_refl]
      -- step two: the kernel, off the store-relation failure
      have simB2 : |E3 wallet tape (fun _ σ t => J h σ t) - expectation wallet (K h)| ≤ eS h := by
        rw [← E3_sim wallet tape (K h), ← E3_sub]
        unfold E3
        apply expectation_abs_le
        intro r
        apply le_trans (expectation_abs_le wallet _ (fun σ => if same h σ then 0 else 1) ?_)
        · apply expectation_mono
          intro σ
          by_cases hs : same h σ
          · simp only [hs, if_true]
            exact expectation_nonneg _ _ (fun t => by split <;> norm_num)
          · simp only [hs, if_false]
            have all : ∀ t, bS h r σ t := fun t => sameBad h r σ t hs
            simp only [all, if_true, expectation_const, le_refl]
        · intro σ
          by_cases hs : same h σ
          · simp only [hs, if_true]
            rw [expectation_sub, ← kernel h hra σ hs, expectation_const, sub_self, abs_zero]
          · simp only [hs, if_false]
            rw [expectation_sub, expectation_const]
            have up := expectation_le_const tape (J h σ) 1 (fun t => (hJ h σ t).2)
            have lo := expectation_nonneg tape (J h σ) (fun t => (hJ h σ t).1)
            have := hK h σ
            rw [abs_le]; constructor <;> linarith
      have a1 := abs_le.mp realB
      have a2 := abs_le.mp simB1
      have a3 := abs_le.mp simB2
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    · obtain ⟨same', nz, kz⟩ := nonRA h hra
      have eqRS : E3 wallet tape (R h) = E3 wallet tape (S h) := by
        unfold E3; simp only [same']
      have n0 : expectation wallet (N h) = 0 := by
        rw [show N h = fun _ => 0 from funext nz, expectation_const]
      have k0 : expectation wallet (K h) = 0 := by
        rw [show K h = fun _ => 0 from funext kz, expectation_const]
      rw [eqRS, n0, k0]
      simp only [sub_self, abs_zero]
      linarith
  have avg := average_abs_le _ _ per
  rw [average_sub, average_sub, average_sub, average_add, average_smul] at avg
  have c := abs_le.mp comparison
  have d := abs_le.mp avg
  rw [abs_le]; constructor <;> linarith [c.1, c.2, d.1, d.2]

end ManySpend.FiniteLaw
end
#print axioms ManySpend.FiniteLaw.expectation_points
#print axioms ManySpend.FiniteLaw.abstract_cut
