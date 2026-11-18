import AspisRR146Sampling

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146.Core
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round142 (Mode replay)
open AspisRR.Round143 (eager eager_complete eager_eval eager_replay)
attribute [local instance] Classical.propDecidable
variable {I A O R : Type} [DecidableEq I]

private theorem put_complete (D : Table I A) (H : I → A) (i : I) :
    complete (put D i (complete D H i)) H = complete D H := by
  funext x; by_cases h : x = i <;> simp [complete,put,h]

private theorem eager_congr (H K : I → A) (pre : Program I A R) (D : Table I A)
    (eq : complete D H = complete D K) : eager H pre D = eager K pre D := by
  induction pre generalizing D with
  | done _ => rfl
  | ask i k ih =>
    have he : complete (put D i (complete D K i)) H =
        complete (put D i (complete D K i)) K := by
      rw [← eq,put_complete,eq,put_complete]
    simp only [eager,eq]
    exact congrArg (fun r : View I A R × Table I A =>
      (((i,complete D K i)::r.1.1,r.1.2),r.2)) (ih _ _ he)

def pipeline (S : I → Prop) (pre : Program I A R)
    (p : Code I A O) (D : Table I A) (u : Nat → A) (H : I → A) :=
  let r := eager H pre D
  (r.1,sampledView S H u p r.2 (fun _ => none) 0)

private theorem pipeline_congr (S : I → Prop)
    (pre : Program I A R) (p : Code I A O) (D : Table I A)
    (u : Nat → A) (H K : I → A) (eq : complete D H = complete D K) :
    pipeline S pre p D u H = pipeline S pre p D u K := by
  have he := eager_congr H K pre D eq
  have hf : complete (eager K pre D).2 H = complete (eager K pre D).2 K := by
    rw [← he,eager_complete,he,eager_complete]; exact eq
  simp only [pipeline,he]
  rw [sample_congr S p _ _ u 0 H K hf]

/-- Deferred sampling after any adaptive prefix; its entire log and arbitrary
retained state are visible to the test. No prefix budget or freshness premise. -/
theorem prefix_expectation [Fintype I] [Fintype A] [Nonempty A]
    (S : I → Prop) (default : A) (n : Nat)
    (pre : Program I A R) (p : Code I A O) (bound : Bounded n p)
    (D : Table I A)
    (test : View I A R × (View I A (Option O) × (I → A)) → ℚ) :
    mean (fun H => test (eval (complete D H) pre,
      realModes (complete D H) p (fun _ => none) 0,complete D H)) =
      mean (fun u : Fin n → A => mean (fun H =>
        test (pipeline S pre p D (Round141.extend default u) H))) := by
  induction pre generalizing D test with
  | done r =>
    exact cached_expectation S default n p bound D (fun _ => none) 0
      (fun z => test (([],r),z))
  | ask i k ih =>
    cases hd : D i with
    | some a =>
      have hu : put D i a = D := by
        funext x; by_cases h : x = i <;> simp [put,h,hd]
      simpa only [eval,complete,hd,Option.getD_some,pipeline,eager,hu] using
        ih a D (fun z => test (((i,a)::z.1.1,z.1.2),z.2))
    | none =>
      have left : mean (fun H => test (eval (complete D H) (.ask i k),
          realModes (complete D H) p (fun _ => none) 0,complete D H)) =
          mean (fun a => mean (fun H => test
            (((i,a)::(eval (complete (put D i a) H) (k a)).1,
              (eval (complete (put D i a) H) (k a)).2),
              realModes (complete (put D i a) H) p (fun _ => none) 0,
              complete (put D i a) H))) := by
        rw [resample_cell i]
        apply mean_congr; intro a
        apply mean_congr; intro H
        rw [complete_resample D H i a hd]
        simp only [eval,complete_put_at]
      rw [left]
      have step (a : A) := ih a (put D i a)
        (fun z => test (((i,a)::z.1.1,z.1.2),z.2))
      simp_rw [step]
      rw [mean_comm (fun a (u : Fin n → A) => _)]
      apply mean_congr; intro u
      symm
      rw [resample_cell i]
      apply mean_congr; intro a
      apply mean_congr; intro H
      have eq : complete (put D i a) (Function.update H i a) =
          complete (put D i a) H := by
        funext x; by_cases h : x = i <;> simp [complete,put,h]
      have pc := pipeline_congr S (k a) p (put D i a)
        (Round141.extend default u) _ _ eq
      simpa only [pipeline,eager,complete,hd,Option.getD_none,Function.update_self] using
        congrArg (fun z : View I A R × (View I A (Option O) × (I → A)) =>
          test (((i,a)::z.1.1,z.1.2),z.2)) pc

#print axioms eager_complete
#print axioms eager_eval
#print axioms eager_replay
#print axioms prefix_expectation
end AspisRR.Round146.Core
