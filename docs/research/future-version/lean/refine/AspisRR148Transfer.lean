import AspisRR148Hit

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round148
open Round147
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round139 (touched)
attribute [local instance] Classical.propDecidable
variable {I A O R Z : Type} [DecidableEq I]

private theorem avg_mono {X : Type} [Fintype X] (f g : X → ℚ)
    (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
private theorem avg_add {X : Type} [Fintype X] (f g : X → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean,Finset.sum_add_distrib,add_div]


/-- Keep the safe Hit branch before paying the single Bad union. -/
theorem cached_hidden_le (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (cov : Coverage S det p H) :
    Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre p post) ≤
      (if ¬Round146.Alias S H u p ∧
        Hit S det H (run S H u p) (post (run S H u p).2 (eval H pre).2)
      then (1:ℚ) else 0) +
      Round146.score (fun _ : Unit => Round146.Bad S H u pre p) () := by
  by_cases hb : Round146.Bad S H u pre p
  · unfold Round146.score Round146.Core.score
    simp only [hb,ite_true]
    split_ifs <;> norm_num
  · have na : ¬Round146.Alias S H u p := fun h => hb (Or.inl h)
    simpa only [na,not_false_eq_true,true_and] using Round147.cached_hidden_le S H u pre p post det cov

theorem actual_hidden_transfer [Fintype I] [Fintype A] [Nonempty A]
    (S : I → Prop) (default : A) (n : Nat)
    (pre : Program I A R) (p : Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bound : Round146.Bounded n p) (valid : Round146.Valid p (fun _ => False))
    (cov : ∀ H, Coverage S det p H) :
    mean (fun H => Round146.score (HiddenEvent S det) (Round146.actual H pre p post)) ≤
      mean (fun H => mean (fun u : Fin n → A =>
        if ¬Round146.Alias S H (Round141.extend default u) p ∧
        Hit S det H (run S H (Round141.extend default u) p)
          (post (run S H (Round141.extend default u) p).2 (eval H pre).2) then (1:ℚ) else 0)) +
      mean (fun H => mean (fun u : Fin n → A =>
        Round146.score (fun _ : Unit => Round146.Bad S H (Round141.extend default u) pre p) ())) := by
  rw [Round146.retained_sampling S default n pre p post bound valid]
  have h := avg_mono _ _ (fun H => avg_mono _ _ (fun u : Fin n → A =>
    cached_hidden_le S H (Round141.extend default u) pre p post det (cov H)))
  simpa only [avg_add] using h

#print axioms cached_hidden_le
#print axioms actual_hidden_transfer
end AspisRR.Round148
