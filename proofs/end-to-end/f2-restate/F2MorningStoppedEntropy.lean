import F2MorningTapeSplit

/-! A bounded stopping rule for chronological raw entropy calls.
The history includes the requested width and complete result of each reached
fill, including failures. The cursor counts attempted fills. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall ManySpend.PublicSampler ManySpend.FiniteLaw
open AspisE2E.F2Keyed
open PTOP.T1AssemblyPivot (indicator)

abbrev EntropyReceipt (S R : Type) := Option R × List (Nat × S)

def runEntropyCursor {S R : Type} :
    Nat → Program Nat S R → List S → EntropyReceipt S R × List S
  | _, .done result, tape => ((some result, []), tape)
  | 0, .ask _ _, tape => ((none, []), tape)
  | _ + 1, .ask _ _, [] => ((none, []), [])
  | fuel + 1, .ask width next, answer :: tail =>
    let result := runEntropyCursor fuel (next answer) tail
    ((result.1.1, (width, answer) :: result.1.2), result.2)

theorem runEntropyCursor_suffix {S R : Type} (fuel : Nat)
    (p : Program Nat S R) (raw : List S) :
    (runEntropyCursor fuel p raw).2 =
      raw.drop (runEntropyCursor fuel p raw).1.2.length := by
  induction fuel generalizing p raw with
  | zero => cases p <;> rfl
  | succ fuel ih =>
    cases p with
    | done result => rfl
    | ask width next =>
      cases raw with
      | nil => rfl
      | cons answer tail =>
        exact ih (next answer) tail

private theorem tapeObservation_size_eq {S : Type} (fill : Law S) (test : List S → ℚ)
    {n m : Nat} (h : n = m) :
    expectation (tapeLaw fill n) (fun raw => test (List.ofFn raw)) =
      expectation (tapeLaw fill m) (fun raw => test (List.ofFn raw)) := by
  cases h
  rfl

private theorem iid_tape_take_expectation {S : Type} (fill : Law S)
    (n m : Nat) (test : List S → ℚ) :
    expectation (tapeLaw fill (n + m)) (fun raw => test ((List.ofFn raw).take m)) =
      expectation (tapeLaw fill m) (fun raw => test (List.ofFn raw)) := by
  rw [tapeObservation_size_eq fill (fun raw => test (raw.take m)) (Nat.add_comm n m)]
  rw [iid_tape_split_expectation fill m n (fun raw => test (raw.take m))]
  congr 1
  funext front
  simp only [List.take_left' (List.length_ofFn), expectation_const]

/-- Independence is derived from the original full tape product and
causality of the stopping rule. The stopped receipt may include a
successful result, an entropy error, or a bounded truncation. -/
theorem stoppedEntropy_factors {S R : Type} (fill : Law S) (n m : Nat)
    (p : Program Nat S R) (test : EntropyReceipt S R → List S → ℚ) :
    expectation (tapeLaw fill (n + m)) (fun raw =>
      let execution := runEntropyCursor n p (List.ofFn raw)
      test execution.1 (execution.2.take m)) =
      expectation (tapeLaw fill n) (fun front =>
        let receipt := (runEntropyCursor n p (List.ofFn front)).1
        expectation (tapeLaw fill m) (fun tail => test receipt (List.ofFn tail))) := by
  induction n generalizing p test with
  | zero =>
    cases p with
    | done result =>
      simpa only [runEntropyCursor, tapeLaw, expectation_point] using
        iid_tape_take_expectation fill 0 m (test (some result, []))
    | ask width next =>
      simpa only [runEntropyCursor, tapeLaw, expectation_point] using
        iid_tape_take_expectation fill 0 m (test (none, []))
  | succ n ih =>
    cases p with
    | done result =>
      simpa only [runEntropyCursor, expectation_const] using
        iid_tape_take_expectation fill (n + 1) m (test (some result, []))
    | ask width next =>
      have he : n + 1 + m = (n + m) + 1 := by omega
      rw [tapeObservation_size_eq fill (fun raw =>
        let execution := runEntropyCursor (n + 1) (.ask width next) raw
        test execution.1 (execution.2.take m)) he]
      simp only [tapeLaw, expectation_bind, expectation_push, List.ofFn_succ,
        Fin.cons_zero, Fin.cons_succ, runEntropyCursor]
      apply congrArg (expectation fill)
      funext answer
      exact ih (next answer) (fun receipt tail => test (receipt.1, (width, answer) :: receipt.2) tail)

/-- The event can test a recorded failure and the exact stopped cursor.
This is the unnormalized law and includes every error and overflow. -/
theorem stoppedEntropy_event_factors {S R : Type} (fill : Law S) (n m : Nat)
    (p : Program Nat S R) (preEvent : EntropyReceipt S R → Prop) (suffix : List S → Prop) :
    (tapeLaw fill (n + m)).mass (fun raw =>
      let execution := runEntropyCursor n p (List.ofFn raw)
      preEvent execution.1 ∧ suffix (execution.2.take m)) =
      (tapeLaw fill n).mass (fun raw => preEvent (runEntropyCursor n p (List.ofFn raw)).1) *
        (tapeLaw fill m).mass (fun raw => suffix (List.ofFn raw)) := by
  simp only [mass_expectation]
  rw [stoppedEntropy_factors fill n m p (fun pre tail => indicator (preEvent pre ∧ suffix tail))]
  have h (pre : EntropyReceipt S R) :
      expectation (tapeLaw fill m) (fun tail => indicator (preEvent pre ∧ suffix (List.ofFn tail))) =
        expectation (tapeLaw fill m) (fun tail => indicator (suffix (List.ofFn tail))) *
          indicator (preEvent pre) := by
    by_cases hp : preEvent pre
    · rw [show indicator (preEvent pre) = 1 from by simp [indicator, hp], mul_one]
      congr 1
      funext tail
      by_cases ht : suffix (List.ofFn tail) <;> simp [indicator, hp, ht]
    · simp only [indicator, hp, false_and, ite_false, expectation_const, mul_zero]
  simp_rw [h, expectation_smul]
  ac_rfl

/-- The continuation may use all of the stopped receipt to select its
next program. The full run still has the same law as sequentially
drawing an independent continuation slice from the original fill law. -/
theorem stoppedEntropy_nextProgram {S R T : Type} (fill : Law S) (n m : Nat)
    (first : Program Nat S R) (next : EntropyReceipt S R → Program Nat S T)
    (test : EntropyReceipt S R → EntropyReceipt S T → ℚ) :
    expectation (tapeLaw fill (n + m)) (fun raw =>
      let execution := runEntropyCursor n first (List.ofFn raw)
      test execution.1 (runEntropyCursor m (next execution.1) (execution.2.take m)).1) =
      expectation (tapeLaw fill n) (fun front =>
        let receipt := (runEntropyCursor n first (List.ofFn front)).1
        expectation (tapeLaw fill m) (fun tail =>
          test receipt (runEntropyCursor m (next receipt) (List.ofFn tail)).1)) :=
  stoppedEntropy_factors fill n m first
    (fun receipt tail => test receipt (runEntropyCursor m (next receipt) tail).1)

/-- A whole-tape comparison is sufficient before stopping. Its error
is paid once on a joint prefix/continuation event, including a refusal.
No conditional comparison on the post-failure slice is assumed. -/
theorem stoppedEntropy_rawComparison {S R : Type} (fill : Law S) (n m : Nat)
    (actual : Law (Fin (n + m) → S)) (p : Program Nat S R)
    (preEvent : EntropyReceipt S R → Prop) (suffixEvent : List S → Prop) (error : ℚ)
    (hRaw : ∀ event, actual.mass event ≤ (tapeLaw fill (n + m)).mass event + error) :
    actual.mass (fun raw =>
      let execution := runEntropyCursor n p (List.ofFn raw)
      preEvent execution.1 ∧ suffixEvent (execution.2.take m)) ≤
      (tapeLaw fill n).mass (fun raw => preEvent (runEntropyCursor n p (List.ofFn raw)).1) *
        (tapeLaw fill m).mass (fun raw => suffixEvent (List.ofFn raw)) + error := by
  rw [← stoppedEntropy_event_factors fill n m p preEvent suffixEvent]
  apply hRaw

#print axioms runEntropyCursor_suffix
#print axioms stoppedEntropy_factors
#print axioms stoppedEntropy_event_factors
#print axioms stoppedEntropy_nextProgram
#print axioms stoppedEntropy_rawComparison
end AspisE2E.F2Morning
