import AspisGenericAdaptiveGuessing
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Independent-view and transported-view corollaries. All carriers generic. -/
set_option autoImplicit false
noncomputable section
namespace AspisGeneric
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable

private theorem mean_bound {T : Type} [Fintype T] [Nonempty T]
    (f : T → ℚ) (c : ℚ) (bound : ∀ t, f t ≤ c) : mean f ≤ c := by
  calc
    _ ≤ mean (fun _ : T => c) := by
      unfold mean
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum (fun t _ => bound t)) (Nat.cast_nonneg _)
    _ = c := mean_const c

/-- Arbitrary finite view law; the vector is independently product-uniform.
The view includes the guesser's coins and any independent feedback tape.
Choices can depend arbitrarily on the view and every prior miss. -/
theorem adaptive_guessing_view {A O : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype O] (weight : O → ℚ) (nonnegative : ∀ o, 0 ≤ weight o)
    (normalized : ∑ o, weight o = 1) (B W : Nat)
    (choose : O → List A → Option A) (budget : W < Fintype.card A) :
    (∑ o, weight o * mean (fun v : Fin B → A =>
      if hits (choose o) v W = true then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(Fintype.card A-(W:ℚ)) := by
  calc
    _ ≤ ∑ o, weight o * ((W:ℚ)*B/(Fintype.card A-(W:ℚ))) := by
      apply Finset.sum_le_sum
      intro o _
      exact mul_le_mul_of_nonneg_left (adaptive_guessing B W (choose o) budget) (nonnegative o)
    _ = _ := by rw [← Finset.sum_mul,normalized,one_mul]

/-- First-hit mass at position j in the ORIGINAL vector experiment. -/
theorem first_hit_law {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (B : Nat) (choose : List A → Option A) (j : Nat) :
    mean (fun v : Fin B → A =>
      if hits choose v j = false ∧ hits choose v (j+1) = true then (1:ℚ) else 0) =
      survival B choose j - survival B choose (j+1) := by
  rw [← survival_law,← survival_law]
  have point : ∀ v : Fin B → A,
      (if hits choose v j = false ∧ hits choose v (j+1) = true then (1:ℚ) else 0) =
        (if hits choose v j = false then 1 else 0) -
        (if hits choose v (j+1) = false then 1 else 0) := by
    intro v
    cases h : hits choose v j
    · cases hn : hits choose v (j+1) <;> simp [h,hn]
    · have hn : hits choose v (j+1) = true := by simp [hits,h]
      simp [h,hn]
  rw [mean_congr point]
  simp [mean,Finset.sum_sub_distrib,sub_div]

/-- The conditional bound explicitly on first-hit/reach masses. -/
theorem conditional_first_hit {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (B : Nat) (choose : List A → Option A) (j : Nat)
    (budget : j < Fintype.card A) (positive : 0 < survival B choose j) :
    mean (fun v : Fin B → A =>
      if hits choose v j = false ∧ hits choose v (j+1) = true then (1:ℚ) else 0) /
    mean (fun v : Fin B → A => if hits choose v j = false then (1:ℚ) else 0) ≤
      (B:ℚ)/(Fintype.card A-(j:ℚ)) := by
  rw [first_hit_law,survival_law]
  exact conditional_step B choose j budget positive

private theorem mean_public_comm {T I A O : Type} [Fintype T]
    [DecidableEq I] [Fintype A] (p : Program I A O)
    (t : Table I A) (score : T → O → ℚ) :
    mean (fun s => lazyMean p t (fun r => score s r.2)) =
      lazyMean p t (fun r => mean (fun s => score s r.2)) := by
  induction p generalizing t with
  | done o => rfl
  | ask i next ih =>
      cases hit : t i with
      | some a => simp only [lazyMean,hit]; exact ih a t
      | none =>
          simp only [lazyMean,hit]
          rw [mean_comm]
          exact mean_congr (fun a => ih a (put t i a))

private theorem lazy_public_bound {I A O : Type} [Fintype A] [Nonempty A]
    [DecidableEq I] (p : Program I A O) (t : Table I A)
    (score : O → ℚ) (c : ℚ) (bound : ∀ o, score o ≤ c) :
    lazyMean p t (fun r => score r.2) ≤ c := by
  induction p generalizing t with
  | done o => exact bound o
  | ask i next ih =>
      cases hit : t i with
      | some a => simpa only [lazyMean,hit] using ih a t
      | none =>
          simp only [lazyMean,hit]
          exact mean_bound _ c (fun a => ih a (put t i a))

/-- Composition of joint transport and adaptive guessing. The full histories
may depend on the vector, but their public outputs obey the syntactic joint
transport conditions. No posterior-uniformity or desired-bound premise. -/
theorem transported_adaptive_guessing {I A O V : Type}
    [Fintype A] [Nonempty A] [Fintype V] [Nonempty V] [DecidableEq V]
    [DecidableEq I] (B W : Nat)
    (D : (Fin B → V) → (Fin B → V) → I → I → (A ≃ A) → Prop)
    (p : (Fin B → V) → Program I A O) (t : (Fin B → V) → Table I A)
    (baseline : Table I A)
    (base : ∀ v i a, baseline i = some a → t v i = some a)
    (control : ∀ v w, ControlOblivious (D v w) (p v) (p w))
    (coverage : ∀ v w, FreshCoverage (D v w) (p v) (p w) (t v) (t w))
    (choose : O → List V → Option V) (budget : W < Fintype.card V) :
    mean (fun v => lazyMean (p v) (t v) (fun r =>
      if hits (choose r.2) v W = true then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(Fintype.card V-(W:ℚ)) := by
  rw [VectorHiddenHistoryTransport B D p t baseline base control coverage
    (fun o v => if hits (choose o) v W = true then (1:ℚ) else 0)]
  apply mean_bound
  intro v
  rw [← vector_uniform_product]
  rw [mean_public_comm (p v) (t v)
    (fun w o => if hits (choose o) w W = true then (1:ℚ) else 0)]
  exact lazy_public_bound (p v) (t v) _ _ (fun o => adaptive_guessing B W (choose o) budget)

/-- 256-bit alphabet instance, still generic and unrelated to a protocol type. -/
theorem adaptive_guessing_256 {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (card : Fintype.card A = 2^256) (B W : Nat) (choose : List A → Option A)
    (budget : W < 2^256) :
    mean (fun v : Fin B → A => if hits choose v W = true then (1:ℚ) else 0) ≤
      (W:ℚ)*B/((2:ℚ)^256-(W:ℚ)) := by
  have bound := adaptive_guessing B W choose (by simpa [card] using budget)
  simpa only [card,Nat.cast_pow,Nat.cast_ofNat] using bound

/-- The unrestricted formula is false at W = |A|. This tiny diagnostic
records the necessary parameter range instead of silently asserting it. -/
theorem zero_denominator_counterexample :
    ¬ (mean (fun v : Fin 1 → Unit =>
        if hits (fun _ => some ()) v 1 = true then (1:ℚ) else 0) ≤
      (1:ℚ)*1/((Fintype.card Unit:ℚ)-1)) := by
  have h : ∀ v : Fin 1 → Unit, hits (fun _ => some ()) v 1 = true := by
    intro v
    simp [hits,past]
  simp [h,mean_const]

#print axioms zero_denominator_counterexample
#print axioms adaptive_guessing_view
#print axioms first_hit_law
#print axioms conditional_first_hit
#print axioms transported_adaptive_guessing
#print axioms adaptive_guessing_256
end AspisGeneric
