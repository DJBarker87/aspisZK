import F2MorningProbeCommonTape
import F2MorningSelectedTape

/-! A simulator call selects its row from the current history. Each call
has a fresh roster draw, so sampling only that row preserves the exact law. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall ManySpend.FiniteLaw
open ManySpend ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate50P (PC50)
open V1Close (PublicProtocol)

variable {History Coin : Type} {m : Nat} {T : Fin m → Type}
variable (wallet : Law Coin) (tape : ∀ j, Law (T j))
variable (select : History → Coin → Fin m)
variable (step : (h : History) → (c : Coin) → T (select h c) → History)

/-- Sample the old all-row product and use precisely the active row. -/
def fullRowStep (h : History) : Law History :=
  bind wallet fun c =>
    push (Multi.piLaw m T tape) (fun t => step h c (t (select h c)))

/-- Sample only the active row. Selection may use the entire retained
history, including the results of earlier queries and refusals. -/
def lazyRowStep (h : History) : Law History :=
  bind wallet fun c => push (tape (select h c)) (step h c)

theorem lazyRowStep_expectation (h : History) (test : History → ℚ) :
    expectation (fullRowStep wallet tape select step h) test =
      expectation (lazyRowStep wallet tape select step h) test := by
  simp only [fullRowStep, lazyRowStep, expectation_bind, expectation_push]
  congr 1
  funext c
  exact Multi.piLaw_coordinate m T tape (select h c) (fun t => test (step h c t))

/-- Bind a fresh conditional step at every replay ordinal. -/
def adaptiveRows (run : History → Law History) : Nat → History → Law History
  | 0, h => point h
  | n+1, h => bind (run h) (adaptiveRows run n)

theorem adaptiveRows_expectation (n : Nat) (h : History) (test : History → ℚ) :
    expectation (adaptiveRows (fullRowStep wallet tape select step) n h) test =
      expectation (adaptiveRows (lazyRowStep wallet tape select step) n h) test := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [adaptiveRows, expectation_bind, ih]
    exact lazyRowStep_expectation wallet tape select step h _

/-- Interpret the original eager campaign tape using each ordinal's
row selected from the previous replay history. -/
def replayRows : (n : Nat) → History → (Fin n → Coin × (∀ j, T j)) → History
  | 0, h, _ => h
  | n+1, h, xs =>
    let c := (xs 0).1
    replayRows n (step h c ((xs 0).2 (select h c))) (Fin.tail xs)

theorem replayRows_expectation (n : Nat) (h : History) (test : History → ℚ) :
    expectation (tapeLaw
      (bind wallet fun c => push (Multi.piLaw m T tape) (fun t => (c,t))) n)
      (fun xs => test (replayRows select step n h xs)) =
    expectation (adaptiveRows (lazyRowStep wallet tape select step) n h) test := by
  rw [← adaptiveRows_expectation wallet tape select step]
  induction n generalizing h with
  | zero => simp only [tapeLaw, replayRows, adaptiveRows, expectation_point]
  | succ n ih =>
    simp only [tapeLaw, replayRows, adaptiveRows, fullRowStep, expectation_bind,
      expectation_push, Fin.cons_zero, Fin.tail_cons]
    congr 1
    funext c
    congr 1
    funext t
    exact ih (step h c (t (select h c)))

/-- The normalized simulator product is the original full-row step law.
A row chosen from current history therefore needs only its own tape. -/
theorem replayCoin_singleRow {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    {pivot : Fin 10 → Bool} (P : Fin m → PublicProtocol pivot K E)
    (mu : Law PC50) (pick : History → PC50 → Fin m)
    (resume : (h : History) → (c : PC50) → Multi.TapeFor P (pick h c) → History)
    (h : History) (test : History → ℚ) :
    expectation (replayCoinLaw P mu) (fun t => test (resume h t.1 (t.2 (pick h t.1)))) =
      expectation (lazyRowStep mu (Multi.rowTapeLaw P) pick resume h) test := by
  simpa only [replayCoinLaw, fullRowStep, expectation_bind, expectation_push] using
    (lazyRowStep_expectation mu (Multi.rowTapeLaw P) pick resume h test)

#print axioms adaptiveRows_expectation
#print axioms replayRows_expectation
#print axioms replayCoin_singleRow
end AspisE2E.F2Morning.Probe
