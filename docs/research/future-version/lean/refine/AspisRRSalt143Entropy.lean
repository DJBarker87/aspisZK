import AspisRRSalt143Pair

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt143
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.RoundSalt2
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

def ind (p : Prop) [Decidable p] : ℚ := if p then 1 else 0
abbrev EntropyDraw := State × State
def badDraw (v : EntropyDraw) : Prop := v.1 = zeroSeed ∨ v.2 = zeroSeed
def exhaustedEntropy (r : Nat) (v : Fin r → EntropyDraw) : Prop := ∀ i, badDraw (v i)
abbrev EntropyCoins (n : Nat) := Fin (8*n) → Fin 16 → EntropyDraw
def entropyFailure (n : Nat) (coins : EntropyCoins n) : Prop :=
  ∃ a, exhaustedEntropy 16 (coins a)
def entropyTerm (n : Nat) : ℚ := (8*n : Nat) * (2 / (2:ℚ)^256)^16

private theorem mean_left {A : Type} [Fintype A] (c : ℚ) (f : A → ℚ) :
    mean (fun a => c * f a) = c * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_right {A : Type} [Fintype A] (f : A → ℚ) (c : ℚ) :
    mean (fun a => f a * c) = mean f * c := by
  simp only [mean, ← Finset.sum_mul, div_mul_eq_mul_div]

private theorem zero_mass : mean (fun s : State => ind (s = zeroSeed)) = 1/(2:ℚ)^256 := by
  have generic {A : Type} [Fintype A] [DecidableEq A] (a : A) :
      mean (fun x : A => ind (a = x)) = 1/(Fintype.card A : ℚ) := by
    unfold ind mean
    simp only []
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a)]
  simpa only [eq_comm, card_State, Nat.cast_pow, Nat.cast_ofNat] using generic zeroSeed

theorem bad_draw_bound : mean (fun d : EntropyDraw => ind (badDraw d)) ≤ 2/(2:ℚ)^256 := by
  have h := FS.mean_mono (fun d : EntropyDraw => show ind (badDraw d) ≤
      ind (d.1 = zeroSeed) + ind (d.2 = zeroSeed) by
    by_cases a : d.1 = zeroSeed <;> by_cases b : d.2 = zeroSeed <;>
      simp [ind, badDraw, a, b])
  rw [HonestIdeal.mean_add,
    mean_prod (fun a _ : State => ind (a = zeroSeed)),
    mean_prod (fun _ b : State => ind (b = zeroSeed))] at h
  simp only [mean_const, zero_mass] at h
  linarith

/-- Independence of the fresh redraws, proved on their product coin space. -/
theorem exhaustion_law (r : Nat) :
    mean (fun v : Fin r → EntropyDraw => ind (exhaustedEntropy r v)) =
      (mean (fun d : EntropyDraw => ind (badDraw d)))^r := by
  induction r with
  | zero => simp [exhaustedEntropy, ind, mean_const]
  | succ r ih =>
      rw [Round102.mean_fin_succ]
      have point (a : EntropyDraw) (v : Fin r → EntropyDraw) :
          ind (exhaustedEntropy (r+1) (Fin.cons a v)) =
            ind (badDraw a) * ind (exhaustedEntropy r v) := by
        have e : exhaustedEntropy (r+1) (Fin.cons a v) ↔
            badDraw a ∧ exhaustedEntropy r v := by
          simp only [exhaustedEntropy, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        unfold ind
        rw [e]
        by_cases ha : badDraw a <;> by_cases hv : exhaustedEntropy r v <;> simp [ha,hv]
      simp_rw [point, mean_left, ih]
      rw [mean_right, pow_succ]
      ring

theorem exhaustion_bound (r : Nat) :
    mean (fun v : Fin r → EntropyDraw => ind (exhaustedEntropy r v)) ≤
      (2/(2:ℚ)^256)^r := by
  rw [exhaustion_law]
  apply pow_le_pow_left₀
  · exact (mean_nonneg (fun d : EntropyDraw => by unfold ind; split <;> norm_num))
  · exact bad_draw_bound

private theorem coordinate_mean {A : Type} [Fintype A] [Nonempty A]
    {N : Nat} (i : Fin N) (f : A → ℚ) :
    mean (fun coins : Fin N → A => f (coins i)) = mean f := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
      rw [Round102.mean_fin_succ]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, mean_const]
      · simp only [Fin.cons_succ]
        rw [ih j, mean_const]

/-- At most eight entered attempts per call; padding unused attempts only
enlarges the terminal entropy event. No adversary or oracle restriction. -/
theorem entropy_failure_bound (n : Nat) :
    mean (fun coins : EntropyCoins n => ind (entropyFailure n coins)) ≤ entropyTerm n := by
  have point (coins : EntropyCoins n) : ind (entropyFailure n coins) ≤
      ∑ a : Fin (8*n), ind (exhaustedEntropy 16 (coins a)) := by
    by_cases h : entropyFailure n coins
    · obtain ⟨a,ha⟩ := h
      have one := Finset.single_le_sum (f := fun a : Fin (8*n) =>
        ind (exhaustedEntropy 16 (coins a)))
        (fun _ _ => by unfold ind; split <;> norm_num) (Finset.mem_univ a)
      have e : ind (exhaustedEntropy 16 (coins a)) = 1 := ite_eq_left ha
      rw [e] at one
      change (if entropyFailure n coins then (1:ℚ) else 0) ≤ _
      rw [ite_eq_left (show entropyFailure n coins from ⟨a,ha⟩)]
      exact one
    · change (if entropyFailure n coins then (1:ℚ) else 0) ≤ _
      rw [ite_eq_right h]
      exact Finset.sum_nonneg (fun _ _ => by unfold ind; split <;> norm_num)
  calc
    _ ≤ mean (fun coins : EntropyCoins n =>
        ∑ a : Fin (8*n), ind (exhaustedEntropy 16 (coins a))) := FS.mean_mono point
    _ = ∑ a : Fin (8*n), mean (fun coins : EntropyCoins n =>
        ind (exhaustedEntropy 16 (coins a))) := by
      simp only [mean, Finset.sum_div]
      rw [Finset.sum_comm]
    _ = ∑ _a : Fin (8*n), mean (fun v : Fin 16 → EntropyDraw =>
        ind (exhaustedEntropy 16 v)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact coordinate_mean (A := Fin 16 → EntropyDraw) a
        (fun v => ind (exhaustedEntropy 16 v))
    _ ≤ ∑ _a : Fin (8*n), (2/(2:ℚ)^256)^16 :=
      Finset.sum_le_sum (fun _ _ => exhaustion_bound 16)
    _ = entropyTerm n := by simp [entropyTerm]

/-- The explicit terminal entropy arm can be added to any event on the same
coin space with this charge. Identifying an END event with this union is a
separate program-transport obligation. -/
theorem event_with_entropy (n : Nat) (E : EntropyCoins n → Prop) :
    mean (fun coins : EntropyCoins n => ind (E coins ∨ entropyFailure n coins)) ≤
      mean (fun coins : EntropyCoins n => ind (E coins)) + entropyTerm n := by
  have h := FS.mean_mono (fun coins : EntropyCoins n => show
      ind (E coins ∨ entropyFailure n coins) ≤ ind (E coins) + ind (entropyFailure n coins) by
    by_cases a : E coins <;> by_cases b : entropyFailure n coins <;> simp [ind,a,b])
  rw [HonestIdeal.mean_add] at h
  exact h.trans (add_le_add (le_refl _) (entropy_failure_bound n))

#print axioms bad_draw_bound
#print axioms exhaustion_law
#print axioms exhaustion_bound
#print axioms entropy_failure_bound
#print axioms event_with_entropy
end AspisRR.RoundSalt143
end
