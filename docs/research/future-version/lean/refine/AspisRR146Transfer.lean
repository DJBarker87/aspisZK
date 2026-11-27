import AspisRR146Suffix
import AspisRR146Bridge

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146.Core
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round142 (Mode replay)
open AspisRR.Round145 (SharedAgree prefix_agrees)

attribute [local instance] Classical.propDecidable
variable {I A O R Z : Type} [DecidableEq I]

/-- Repaired suffix formula: D1 on its domain, completed fresh cache
elsewhere. The full prefix is retained even on the bad branch. -/
def freshGame (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z) :
    CompleteView I A R O Z :=
  let r := eval H pre
  let D := Round139.cache r.1
  let h := fresh S H D u p (fun _ => none) 0
  let K := fun i => if D i = none then complete (Round139.freshCache S h.1) H i
    else (D i).getD (H i)
  (r,h,eval K (post h.2 r.2))

def Bad (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Code I A O) : Prop :=
  Alias S H u p (fun _ => none) 0 ∨
    PreAny (Round139.cache (eval H pre).1) S H u p (fun _ => none) 0

theorem off_bad (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
    (safe : ¬Bad S H u pre p) :
    cachedGame S H u pre p post = freshGame S H u pre p post := by
  have na : ¬Alias S H u p (fun _ => none) 0 := fun h => safe (Or.inl h)
  have np : ¬PreAny (Round139.cache (eval H pre).1) S H u p (fun _ => none) 0 :=
    fun h => safe (Or.inr h)
  have he := hop12_point S H (Round139.cache (eval H pre).1) u p na np
  have hk := funext (suffix_oracle S H (Round139.cache (eval H pre).1) u p
    (prefix_agrees S H pre) na np)
  simp only [cachedGame,freshGame]
  rw [hk,he]

def score {X : Type} (E : X → Prop) (x : X) : ℚ := if E x then 1 else 0

private theorem avg_mono {X : Type} [Fintype X] (f g : X → ℚ)
    (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

private theorem avg_add {X : Type} [Fintype X] (f g : X → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean; rw [Finset.sum_add_distrib,add_div]

/-- Complete-view event transfer. EVERY premise is visible: finite nonempty
answer alphabet, finite addresses, bounded honest program and structural CACHE
validity. ONE union mass, with Alias charged once. No observer coins are used. -/
theorem event_transfer [Fintype I] [Fintype A] [Nonempty A]
    (S : I → Prop) (default : A) (n : Nat)
    (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
    (bound : Bounded n p) (valid : Valid p (fun _ => False) 0)
    (E : CompleteView I A R O Z → Prop) :
    mean (fun H => score E (actual H pre p post)) ≤
      mean (fun H => mean (fun u : Fin n → A =>
        score E (freshGame S H (Round141.extend default u) pre p post))) +
      mean (fun H => mean (fun u : Fin n → A =>
        score (fun v => Bad S H (Round141.extend default v) pre p) u)) := by
  rw [hop01 S default n pre p post bound valid]
  have point (H : I → A) (u : Fin n → A) :
      score E (cachedGame S H (Round141.extend default u) pre p post) ≤
        score E (freshGame S H (Round141.extend default u) pre p post) +
          score (fun v => Bad S H (Round141.extend default v) pre p) u := by
    by_cases hb : Bad S H (Round141.extend default u) pre p
    · unfold score; split_ifs <;> norm_num
    · rw [off_bad S H (Round141.extend default u) pre p post hb]
      simp [score,hb]
  have h := avg_mono _ _ (fun H => avg_mono _ _ (point H))
  simpa only [avg_add] using h

/-- The exact retained-prefix sampling law is unchanged: revised events
occur only in the subsequent comparison. All tests of the full view. -/
theorem retained_sampling [Fintype I] [Fintype A] [Nonempty A]
    (S : I → Prop) (default : A) (n : Nat)
    (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
    (bound : Bounded n p) (valid : Valid p (fun _ => False) 0)
    (test : CompleteView I A R O Z → ℚ) :
    mean (fun H => test (actual H pre p post)) =
      mean (fun H => mean (fun u : Fin n → A =>
        test (cachedGame S H (Round141.extend default u) pre p post))) :=
  hop01 S default n pre p post bound valid test

#print axioms retained_sampling
#print axioms off_bad
#print axioms event_transfer
end AspisRR.Round146.Core
