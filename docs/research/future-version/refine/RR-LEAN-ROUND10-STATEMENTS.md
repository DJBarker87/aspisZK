# Round 10 full statements

All declarations below are model/oracle-interpreter mathematics. None is an emitted-source refinement or a composed security theorem. Source statements include the definitions that determine the law. No imported cryptographic assumption is discharged.

## AspisRRConditionalTable

```lean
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
```

Compiler-expanded statements and axiom audit (accepted final source):

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/objs:/home/dombarker/project-offloads/future-version-20261111/p0/bind/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
e01f07ed7176588577f75e1d3f10934179b7043a1cf352cba78bfd7aac446a26  /home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRRConditionalTable.lean
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRRConditionalTable.lean:37:27: warning: This simp argument is unused:
  ht

Hint: Omit it from the simp argument list.
  [apply] simp only

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRRConditionalTable.lean:39:17: warning: This simp argument is unused:
  ht

Hint: Omit it from the simp argument list.
  [apply] simp only

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
@eval_capture : ∀ {I A O : Type} (p : Program I A O) (H : I → A) (acc : List (I × A)),
  eval H (capture p acc) = ((eval H p).1, acc ++ (eval H p).1, (eval H p).2)
'AspisRR.ConditionalTable.eval_capture' depends on axioms: [propext]
@lazy_capture : ∀ {I A O : Type} [inst : DecidableEq I] [inst_1 : Fintype A] (p : Program I A O) (t : Table I A)
  (acc : List (I × A)) (f : View I A (View I A O) → ℚ),
  lazyMean (capture p acc) t f = lazyMean p t fun r => f (r.1, acc ++ r.1, r.2)
'AspisRR.ConditionalTable.lazy_capture' depends on axioms: [propext, Classical.choice, Quot.sound]
@chronological_law : ∀ {I A O R : Type} [inst : DecidableEq I] [inst_1 : Fintype A] [Nonempty A] [inst_3 : Fintype I]
  (p : Program I A O) (k : View I A O → Program I A R) (t : Table I A) (score : View I A O → View I A R → ℚ),
  (mean fun H =>
      have v := eval (complete t H) (joined p k);
      score v.2.1 (v.1, v.2.2)) =
    lazyMean p t fun r => lazyMean (k r) (finalTable t r.1) fun s => score r (r.1 ++ s.1, s.2)
'AspisRR.ConditionalTable.chronological_law' depends on axioms: [propext, Classical.choice, Quot.sound]
@joint_tape_law : ∀ {I A O R X : Type} [inst : DecidableEq I] [inst_1 : Fintype A] [Nonempty A] [inst_3 : Fintype I]
  [inst_4 : Fintype X] (p : X → Program I A O) (k : X → View I A O → Program I A R) (t : Table I A)
  (score : X → View I A O → View I A R → ℚ),
  (mean fun x =>
      mean fun H =>
        have v := eval (complete t H) (joined (p x) (k x));
        score x v.2.1 (v.1, v.2.2)) =
    mean fun x => lazyMean (p x) t fun r => lazyMean (k x r) (finalTable t r.1) fun s => score x r (r.1 ++ s.1, s.2)
'AspisRR.ConditionalTable.joint_tape_law' depends on axioms: [propext, Classical.choice, Quot.sound]
@posterior_law : ∀ {I A O R X : Type} [inst : DecidableEq I] [inst_1 : Fintype A] [Nonempty A] [inst_3 : Fintype I]
  [inst_4 : Fintype X] (p : X → Program I A O) (k : X → View I A O → Program I A R) (t : Table I A)
  (gate : X → View I A O → Bool) (score : X → View I A O → View I A R → ℚ),
  ((mean fun x =>
        mean fun H =>
          have v := eval (complete t H) (joined (p x) (k x));
          if gate x v.2.1 = true then score x v.2.1 (v.1, v.2.2) else 0) /
      mean fun x =>
        mean fun H =>
          have v := eval (complete t H) (joined (p x) (k x));
          if gate x v.2.1 = true then 1 else 0) =
    (mean fun x =>
        lazyMean (p x) t fun r =>
          lazyMean (k x r) (finalTable t r.1) fun s => if gate x r = true then score x r (r.1 ++ s.1, s.2) else 0) /
      mean fun x =>
        lazyMean (p x) t fun r => lazyMean (k x r) (finalTable t r.1) fun x_1 => if gate x r = true then 1 else 0
'AspisRR.ConditionalTable.posterior_law' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRRGhostTable

```lean
import AspisRRConditionalTable

/-! Exact finite-coordinate ghost completion against an arbitrary saved cache.
Reserved addresses are fixed BEFORE the independent label/oracle draws.
This ordering is a real restriction: an adaptive payload provider still needs
its chronological source join; fresh addresses alone do not discharge it. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.GhostTable
open AspisV8R19.OracleResampling AspisV8R19.MemoizedProgramLaw
open AspisV8PairedCommitment AspisRR.ConditionalTable
variable {I A O : Type} [DecidableEq I]

/-- Replace just the reserved coordinates, keeping the rest of the tape. -/
def splice (reserved : Finset I) (H : I → A) (labels : reserved → A) : I → A :=
  fun i => if hi : i ∈ reserved then labels ⟨i,hi⟩ else H i

/-- Swap every reserved oracle coordinate with its ghost label coordinate.
The operation is an involution, hence preserves the ORIGINAL product law. -/
def swap (reserved : Finset I) : ((I → A) × (reserved → A)) ≃
    ((I → A) × (reserved → A)) where
  toFun p := (splice reserved p.1 p.2, fun i => p.1 i)
  invFun p := (splice reserved p.1 p.2, fun i => p.1 i)
  left_inv p := by
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ reserved <;> simp [splice,hi]
    · funext i; simp [splice,i.property]
  right_inv p := by
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ reserved <;> simp [splice,hi]
    · funext i; simp [splice,i.property]

/-- Cached entries are immutable; reserving a missing coordinate places its
saved label there. No fresh uniformity is asserted at later disclosure. -/
theorem saved_completion (reserved : Finset I) (t : Table I A)
    (fresh : ∀ i ∈ reserved, t i = none) (H : I → A) (labels : reserved → A) :
    (∀ i a, t i = some a → complete t (splice reserved H labels) i = a) ∧
    (∀ i : reserved, complete t (splice reserved H labels) i = labels i) := by
  constructor
  · intro i a ha; exact complete_cached t _ i a ha
  · intro i
    rw [complete_missing t _ i (fresh i i.property)]
    simp [splice,i.property]

/-- JOINT law of the complete oracle AND all saved labels. Observe can build
all parents, reveal roots, choose later opens, run the final verifier and
extract from its full log. It may also gate/condition on any such disclosure.
No post-selection independence premise is used. -/
theorem completion_law [Fintype I] [Fintype A] [Nonempty A]
    (reserved : Finset I) (t : Table I A)
    (fresh : ∀ i ∈ reserved, t i = none)
    (observe : (I → A) → (reserved → A) → ℚ) :
    mean (fun H => mean (fun labels =>
      observe (complete t (splice reserved H labels)) labels)) =
    mean (fun H => observe (complete t H) (fun i => complete t H i)) := by
  have h := mean_equiv (swap (A := A) reserved)
    (fun p => observe (complete t p.1) (fun i => complete t p.1 i))
  simp only [swap, Equiv.coe_fn_mk] at h
  have hs : ∀ H labels, (fun i : reserved =>
      complete t (splice reserved H labels) i) = labels := by
    intro H labels
    funext i
    exact (saved_completion reserved t fresh H labels).2 i
  simp only [hs] at h
  rw [mean_prod (fun H labels => observe (complete t (splice reserved H labels)) labels),
    mean_prod (fun (H : I → A) (_ : reserved → A) =>
      observe (complete t H) (fun i => complete t H i))] at h
  simpa only [mean_const] using h

/-- A causal source program depending on the saved labels inherits the same
joint law, including its entire ordinary query log. A ghost-to-source read
association is still needed; this theorem does not erase installation reads.
On the right p depends on oracle-derived labels: obtaining those labels as
source data requires charged reads. This is not yet a lazy KS algorithm. -/
theorem program_law [Fintype I] [Fintype A] [Nonempty A]
    (reserved : Finset I) (t : Table I A)
    (fresh : ∀ i ∈ reserved, t i = none)
    (p : (reserved → A) → Program I A O)
    (observe : (reserved → A) → View I A O → ℚ) :
    mean (fun H => mean (fun labels =>
      observe labels (eval (complete t (splice reserved H labels)) (p labels)))) =
    mean (fun H => let labels := fun i : reserved => complete t H i
      observe labels (eval (complete t H) (p labels))) :=
  completion_law reserved t fresh (fun H labels => observe labels (eval H (p labels)))

/-- At an arbitrary chronological cut choose the reserved set from the actual
prefix. Cache conflicts take an explicit failure arm, never an overwrite.
Both sides keep the same prior-table law and joint ghost-label observation.
This does NOT permit choosing reserved addresses after seeing those labels. -/
theorem stopped_cut_law [Fintype I] [Fintype A] [Nonempty A]
    (pre : Program I A O) (t : Table I A)
    (reserve : View I A O → Finset I)
    (observe : (r : View I A O) → (I → A) → (reserve r → A) → ℚ)
    (failure : View I A O → ℚ) :
    lazyMean pre t (fun r =>
      if _hf : ∀ i ∈ reserve r, AspisRR.LazyContext.finalTable t r.1 i = none then
        mean (fun H => mean (fun labels => observe r
          (complete (AspisRR.LazyContext.finalTable t r.1)
            (splice (reserve r) H labels)) labels))
      else failure r) =
    lazyMean pre t (fun r =>
      if _hf : ∀ i ∈ reserve r, AspisRR.LazyContext.finalTable t r.1 i = none then
        mean (fun H => observe r (complete (AspisRR.LazyContext.finalTable t r.1) H)
          (fun i => complete (AspisRR.LazyContext.finalTable t r.1) H i))
      else failure r) := by
  apply congrArg (lazyMean pre t)
  funext r
  split <;> rename_i hf
  · exact completion_law (reserve r) (AspisRR.LazyContext.finalTable t r.1) hf (observe r)
  · rfl

#check @stopped_cut_law
#print axioms stopped_cut_law
#check @saved_completion
#print axioms saved_completion
#check @completion_law
#print axioms completion_law
#check @program_law
#print axioms program_law
#print axioms swap
end AspisRR.GhostTable
end
```

Compiler-expanded statements and axiom audit (accepted final source):

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/objs:/home/dombarker/project-offloads/future-version-20261111/p0/bind/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
9b08c2bd40b1eb71ea9468a8a6bcc6ddb519e6cd4cd4ca7aa8ac98e968463972  /home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRRGhostTable.lean
@stopped_cut_law : ∀ {I A O : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [inst_2 : Fintype A] [Nonempty A]
  (pre : Program I A O) (t : Table I A) (reserve : View I A O → Finset I)
  (observe : (r : View I A O) → (I → A) → (↥(reserve r) → A) → ℚ) (failure : View I A O → ℚ),
  (lazyMean pre t fun r =>
      if _hf : ∀ i ∈ reserve r, LazyContext.finalTable t r.1 i = none then
        mean fun H =>
          mean fun labels => observe r (complete (LazyContext.finalTable t r.1) (splice (reserve r) H labels)) labels
      else failure r) =
    lazyMean pre t fun r =>
      if _hf : ∀ i ∈ reserve r, LazyContext.finalTable t r.1 i = none then
        mean fun H =>
          observe r (complete (LazyContext.finalTable t r.1) H) fun i => complete (LazyContext.finalTable t r.1) H ↑i
      else failure r
'AspisRR.GhostTable.stopped_cut_law' depends on axioms: [propext, Classical.choice, Quot.sound]
@saved_completion : ∀ {I A : Type} [inst : DecidableEq I] (reserved : Finset I) (t : Table I A),
  (∀ i ∈ reserved, t i = none) →
    ∀ (H : I → A) (labels : ↥reserved → A),
      (∀ (i : I) (a : A), t i = some a → complete t (splice reserved H labels) i = a) ∧
        ∀ (i : ↥reserved), complete t (splice reserved H labels) ↑i = labels i
'AspisRR.GhostTable.saved_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
@completion_law : ∀ {I A : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [inst_2 : Fintype A] [Nonempty A]
  (reserved : Finset I) (t : Table I A),
  (∀ i ∈ reserved, t i = none) →
    ∀ (observe : (I → A) → (↥reserved → A) → ℚ),
      (mean fun H => mean fun labels => observe (complete t (splice reserved H labels)) labels) =
        mean fun H => observe (complete t H) fun i => complete t H ↑i
'AspisRR.GhostTable.completion_law' depends on axioms: [propext, Classical.choice, Quot.sound]
@program_law : ∀ {I A O : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [inst_2 : Fintype A] [Nonempty A]
  (reserved : Finset I) (t : Table I A),
  (∀ i ∈ reserved, t i = none) →
    ∀ (p : (↥reserved → A) → Program I A O) (observe : (↥reserved → A) → View I A O → ℚ),
      (mean fun H => mean fun labels => observe labels (eval (complete t (splice reserved H labels)) (p labels))) =
        mean fun H =>
          have labels := fun i => complete t H ↑i;
          observe labels (eval (complete t H) (p labels))
'AspisRR.GhostTable.program_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRR.GhostTable.swap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

