import AspisRRLazyContext

/-! Joint chronological law for an ordinary causal prefix, arbitrary prior
cache, latent finite tape, and a continuation observing the entire prefix.
No conditional uniformity of a previously exposed tape coordinate is used.
The ghost forest still needs a source realization as this causal program. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.ConditionalTable
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment AspisRR.LazyContext
variable {I A O R X : Type} [DecidableEq I] [Fintype A] [Nonempty A]

/-- Retain the exact prefix as terminal data, without making extra queries. -/
def capture : Program I A O → List (I × A) → Program I A (View I A O)
  | .done o, acc => .done (acc,o)
  | .ask i k, acc => .ask i (fun a => capture (k a) (acc ++ [(i,a)]))

omit [DecidableEq I] [Fintype A] [Nonempty A] in
theorem eval_capture (p : Program I A O) (H : I → A) (acc : List (I × A)) :
    eval H (capture p acc) =
      ((eval H p).1, (acc ++ (eval H p).1, (eval H p).2)) := by
  induction p generalizing acc with
  | done o => simp [capture, eval]
  | ask i k ih => simp [capture, eval, ih, List.append_assoc]

omit [Nonempty A] in
theorem lazy_capture (p : Program I A O) (t : Table I A)
    (acc : List (I × A)) (f : View I A (View I A O) → ℚ) :
    lazyMean (capture p acc) t f =
      lazyMean p t (fun r => f (r.1,(acc ++ r.1,r.2))) := by
  induction p generalizing t acc f with
  | done o => simp [capture, lazyMean]
  | ask i k ih =>
    simp only [capture, lazyMean]
    cases ht : t i with
    | some a => simp only [ht]; simpa only [List.append_assoc, List.singleton_append] using ih a t (acc ++ [(i,a)]) _
    | none =>
      simp only [ht]
      apply mean_congr
      intro a
      simpa only [List.append_assoc, List.singleton_append] using ih a (put t i a) (acc ++ [(i,a)]) _

/-- Execute the continuation chronologically and retain the cut in the output.
Its full ordinary log includes the final verifier and any extractor queries. -/
def joined (p : Program I A O) (k : View I A O → Program I A R) :
    Program I A (View I A O × R) :=
  bind (capture p []) fun r => bind (k r) fun o => .done (r,o)

theorem chronological_law [Fintype I] (p : Program I A O)
    (k : View I A O → Program I A R) (t : Table I A)
    (score : View I A O → View I A R → ℚ) :
    mean (fun H => let v := eval (complete t H) (joined p k)
      score v.2.1 (v.1,v.2.2)) =
    lazyMean p t (fun r => lazyMean (k r) (finalTable t r.1)
      (fun s => score r (r.1 ++ s.1,s.2))) := by
  calc
    _ = lazyMean (joined p k) t (fun v => score v.2.1 (v.1,v.2.2)) :=
      exact_oracle_law (joined p k) t _
    _ = _ := by
      unfold joined
      rw [bind_law, lazy_capture]
      apply congrArg (lazyMean p t)
      funext r
      simp only [List.nil_append]
      rw [bind_law]
      apply congrArg (lazyMean (k r) (finalTable t r.1))
      funext s
      simp only [lazyMean, List.append_nil]

/-- Product private tape is sampled ONCE before the prefix. Conditioning
weights this same tape and its prefix table; it never redraws saved labels. -/
theorem joint_tape_law [Fintype I] [Fintype X]
    (p : X → Program I A O) (k : X → View I A O → Program I A R)
    (t : Table I A) (score : X → View I A O → View I A R → ℚ) :
    mean (fun x => mean (fun H =>
      let v := eval (complete t H) (joined (p x) (k x))
      score x v.2.1 (v.1,v.2.2))) =
    mean (fun x => lazyMean (p x) t (fun r =>
      lazyMean (k x r) (finalTable t r.1)
        (fun s => score x r (r.1 ++ s.1,s.2)))) := by
  apply mean_congr
  intro x
  exact chronological_law (p x) (k x) t (score x)

/-- Exact conditional quotient, including zero-mass cuts (both sides use
Lean's total division). For a probability interpretation require positive
cut mass. Gate may disclose arbitrary saved labels or select a failed prefix.
No independence is asserted after this observation. -/
theorem posterior_law [Fintype I] [Fintype X]
    (p : X → Program I A O) (k : X → View I A O → Program I A R)
    (t : Table I A) (gate : X → View I A O → Bool)
    (score : X → View I A O → View I A R → ℚ) :
    (mean (fun x => mean (fun H =>
      let v := eval (complete t H) (joined (p x) (k x))
      if gate x v.2.1 then score x v.2.1 (v.1,v.2.2) else 0))) /
      (mean (fun x => mean (fun H =>
        let v := eval (complete t H) (joined (p x) (k x))
        if gate x v.2.1 then (1 : ℚ) else 0))) =
    (mean (fun x => lazyMean (p x) t (fun r =>
      lazyMean (k x r) (finalTable t r.1) (fun s =>
        if gate x r then score x r (r.1 ++ s.1,s.2) else 0)))) /
      (mean (fun x => lazyMean (p x) t (fun r =>
        lazyMean (k x r) (finalTable t r.1) (fun _ =>
          if gate x r then (1 : ℚ) else 0)))) := by
  rw [joint_tape_law p k t (fun x r s => if gate x r then score x r s else 0),
    joint_tape_law p k t (fun x r _ => if gate x r then (1 : ℚ) else 0)]

#check @eval_capture
#print axioms eval_capture
#check @lazy_capture
#print axioms lazy_capture
#check @chronological_law
#print axioms chronological_law
#check @joint_tape_law
#print axioms joint_tape_law
#check @posterior_law
#print axioms posterior_law
end AspisRR.ConditionalTable
end
