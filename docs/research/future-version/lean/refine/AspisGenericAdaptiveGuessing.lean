import AspisGenericVectorTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A guesser sees an arbitrary independent view (which may include its coins).
Before its first hit its feedback consists only of misses. Its next guess is
an arbitrary function of that view and its complete previous miss history.
None terminates. Each Some is ONE window guess, including repeated guesses.
The hidden vector is sampled once, never resampled in the execution. -/
set_option autoImplicit false
noncomputable section
namespace AspisGeneric
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]

/-- The all-miss branch; after None the history stays fixed forever. -/
def past (choose : List A → Option A) : Nat → List A
  | 0 => []
  | j+1 => match choose (past choose j) with
    | none => past choose j
    | some q => q :: past choose j

def available (choose : List A → Option A) (j : Nat) : Finset A :=
  Finset.univ \ (past choose j).toFinset

/-- Online first-hit execution. Once hit, subsequent choices are not read. -/
def hits {B : Nat} (choose : List A → Option A) (v : Fin B → A) : Nat → Bool
  | 0 => false
  | j+1 => if hits choose v j then true else
      match choose (past choose j) with
      | none => false
      | some q => decide (∃ i, v i = q)

theorem misses_iff {B : Nat} (choose : List A → Option A) (v : Fin B → A) (j : Nat) :
    hits choose v j = false ↔ ∀ i, v i ∈ available choose j := by
  induction j with
  | zero => simp [hits,available,past]
  | succ j ih =>
      cases h : hits choose v j <;> cases eq : choose (past choose j) <;>
        simp_all [hits,available,past,not_exists]
      obtain ⟨i,hi⟩ := ih
      exact ⟨i,fun _ => hi⟩

theorem mean_membership (S : Finset A) (B : Nat) :
    mean (fun v : Fin B → A => if ∀ i, v i ∈ S then (1:ℚ) else 0) =
      ((S.card:ℚ) / Fintype.card A)^B := by
  induction B with
  | zero => simp [mean_const]
  | succ B ih =>
      rw [mean_vector_succ]
      have step : ∀ a : A,
          mean (fun v : Fin B → A => if ∀ i, (Fin.cons a v : Fin (B+1) → A) i ∈ S then (1:ℚ) else 0) =
            if a ∈ S then ((S.card:ℚ)/Fintype.card A)^B else 0 := by
        intro a
        simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
        by_cases h : a ∈ S
        · simpa [h] using ih
        · simp [h,mean_const]
      rw [mean_congr step]
      simp [mean,pow_succ]; ring

/-- Exact survival mass in the original product experiment. -/
def survival (B : Nat) (choose : List A → Option A) (j : Nat) : ℚ :=
  ((available choose j).card / (Fintype.card A:ℚ))^B

theorem survival_law (B : Nat) (choose : List A → Option A) (j : Nat) :
    mean (fun v : Fin B → A => if hits choose v j = false then (1:ℚ) else 0) =
      survival B choose j := by
  simp_rw [misses_iff]
  exact mean_membership _ B

private theorem erase_step (choose : List A → Option A) (j : Nat) :
    available choose (j+1) = match choose (past choose j) with
      | none => available choose j
      | some q => (available choose j).erase q := by
  cases eq : choose (past choose j) <;> ext a <;> simp [available,past,eq,and_comm]

theorem available_budget (choose : List A → Option A) (j : Nat) :
    Fintype.card A ≤ (available choose j).card + j := by
  induction j with
  | zero => simp [available,past]
  | succ j ih =>
      rw [erase_step]
      cases choose (past choose j) with
      | none => simpa using (show Fintype.card A ≤ (available choose j).card + (j+1) by omega)
      | some q =>
          have := Finset.card_erase_eq_ite (s := available choose j) (a := q)
          dsimp only
          split_ifs at this <;> omega

/-- Elementary power loss, proved symbolically by induction in B. -/
theorem power_loss (x y d : ℚ) (B : Nat) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hd : x-y ≤ x*d) :
    x^B-y^B ≤ x^B * (B:ℚ)*d := by
  induction B with
  | zero => simp
  | succ B ih =>
      have xp : 0 ≤ x^B := pow_nonneg (le_trans hy hxy) _
      have yp : y^B ≤ x^B := pow_le_pow_left₀ hy hxy _
      have diff : 0 ≤ x-y := sub_nonneg.mpr hxy
      have a := mul_le_mul_of_nonneg_left ih (le_trans hy hxy)
      have b := mul_le_mul_of_nonneg_left hd xp
      have c := mul_le_mul_of_nonneg_right yp diff
      simp only [pow_succ,Nat.cast_add,Nat.cast_one]
      nlinarith

/-- Survival-weighted one-guess loss. No conditional uniformity on the
original alphabet is assumed. Repeated guesses and early termination cost 0. -/
theorem weighted_step (B : Nat) (choose : List A → Option A) (j : Nat)
    (budget : j < Fintype.card A) :
    survival B choose j - survival B choose (j+1) ≤
      survival B choose j * (B:ℚ) / (Fintype.card A - (j:ℚ)) := by
  have N : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have bj : (j:ℚ) < Fintype.card A := by exact_mod_cast budget
  have lower : (Fintype.card A:ℚ) ≤ (available choose j).card + (j:ℚ) := by
    exact_mod_cast available_budget choose j
  have sub : available choose (j+1) ⊆ available choose j := by
    rw [erase_step]; cases choose (past choose j)
    · exact Finset.Subset.rfl
    · exact Finset.erase_subset _ _
  have small := Finset.card_le_card sub
  have cap := Finset.card_le_univ (available choose j)
  have loss : (available choose j).card ≤ (available choose (j+1)).card + 1 := by
    rw [erase_step]
    cases choose (past choose j) with
    | none => simp
    | some q =>
        have := Finset.card_erase_eq_ite (s := available choose j) (a := q)
        dsimp only
        split_ifs at this <;> omega
  have losq : ((available choose j).card:ℚ) ≤ (available choose (j+1)).card + 1 := by
    exact_mod_cast loss
  have smq : ((available choose (j+1)).card:ℚ) ≤ (available choose j).card := by
    exact_mod_cast small
  have capq : ((available choose j).card:ℚ) ≤ Fintype.card A := by exact_mod_cast cap
  have pos : (0:ℚ) < Fintype.card A - (j:ℚ) := sub_pos.mpr bj
  have key : ((available choose j).card:ℚ) / Fintype.card A -
      (available choose (j+1)).card / Fintype.card A ≤
      ((available choose j).card / (Fintype.card A:ℚ)) *
        (1 / (Fintype.card A - (j:ℚ))) := by
    rw [← sub_div, mul_one_div, div_div]
    apply (div_le_div_iff₀ N (mul_pos N pos)).mpr
    have diff : ((available choose j).card:ℚ) - (available choose (j+1)).card ≤ 1 := by linarith
    have prod := mul_le_mul_of_nonneg_right diff (le_of_lt pos)
    nlinarith

  have h := power_loss
    ((available choose j).card / (Fintype.card A:ℚ))
    ((available choose (j+1)).card / (Fintype.card A:ℚ))
    (1 / (Fintype.card A - (j:ℚ))) B
    (div_nonneg (Nat.cast_nonneg _) N.le)
    ((div_le_div_iff_of_pos_right N).mpr smq)
    key
  simpa [survival,div_eq_mul_inv,mul_assoc] using h

/-- The conditional hit probability is the new first-hit mass divided by
survival. This division is used only when its conditioning mass is positive. -/
theorem conditional_step (B : Nat) (choose : List A → Option A) (j : Nat)
    (budget : j < Fintype.card A) (positive : 0 < survival B choose j) :
    (survival B choose j - survival B choose (j+1)) / survival B choose j ≤
      (B:ℚ) / (Fintype.card A - (j:ℚ)) := by
  apply (div_le_iff₀ positive).mpr
  simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
    weighted_step B choose j budget

/-- Induction retains the survival weight at EACH step before bounding it by
one. W < |A| is the necessary range for the stated positive denominator. -/
theorem survival_weighted_induction (B W : Nat) (choose : List A → Option A)
    (budget : W < Fintype.card A) (j : Nat) (hj : j ≤ W) :
    1 - survival B choose j ≤ (j:ℚ)*B / (Fintype.card A - (W:ℚ)) := by
  have N : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have bw : (W:ℚ) < Fintype.card A := by exact_mod_cast budget
  induction j with
  | zero => simp [survival,available,past,ne_of_gt N]
  | succ j ih =>
      have jW : j ≤ W := by omega
      have jN : j < Fintype.card A := by omega
      have jq : (j:ℚ) ≤ W := by exact_mod_cast jW
      have sj : survival B choose j ≤ 1 := by
        unfold survival
        apply pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) N.le)
        apply (div_le_one₀ N).mpr
        exact_mod_cast Finset.card_le_univ (available choose j)
      have step := weighted_step B choose j jN
      have denom : (B:ℚ)/(Fintype.card A-(j:ℚ)) ≤
          (B:ℚ)/(Fintype.card A-(W:ℚ)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      have weight : survival B choose j * ((B:ℚ)/(Fintype.card A-(j:ℚ))) ≤
          (B:ℚ)/(Fintype.card A-(W:ℚ)) := by
        calc
          _ ≤ (B:ℚ)/(Fintype.card A-(j:ℚ)) :=
            mul_le_of_le_one_left (div_nonneg (Nat.cast_nonneg B) (by linarith)) sj
          _ ≤ _ := denom
      have prev := ih jW
      rw [mul_div_assoc] at step
      calc
        _ = (1-survival B choose j) +
            (survival B choose j-survival B choose (j+1)) := by ring
        _ ≤ (j:ℚ)*B/(Fintype.card A-(W:ℚ)) +
            (B:ℚ)/(Fintype.card A-(W:ℚ)) := add_le_add prev (step.trans weight)
        _ = _ := by push_cast; ring

/-- Generic adaptive guessing lemma, for ONE original jointly uniform vector. -/
theorem adaptive_guessing (B W : Nat) (choose : List A → Option A)
    (budget : W < Fintype.card A) :
    mean (fun v : Fin B → A => if hits choose v W = true then (1:ℚ) else 0) ≤
      (W:ℚ)*B / (Fintype.card A - (W:ℚ)) := by
  have complement : mean (fun v : Fin B → A =>
      if hits choose v W = true then (1:ℚ) else 0) = 1 - survival B choose W := by
    rw [← survival_law]
    have point : ∀ v : Fin B → A,
        (if hits choose v W = true then (1:ℚ) else 0) =
          1 - (if hits choose v W = false then 1 else 0) := by
      intro v; cases hits choose v W <;> norm_num
    rw [mean_congr point]
    simp [mean,Finset.sum_sub_distrib,sub_div]
  rw [complement]
  exact survival_weighted_induction B W choose budget W le_rfl

#print axioms misses_iff
#print axioms mean_membership
#print axioms survival_law
#print axioms available_budget
#print axioms power_loss
#print axioms weighted_step
#print axioms conditional_step
#print axioms survival_weighted_induction
#print axioms adaptive_guessing
end AspisGeneric
