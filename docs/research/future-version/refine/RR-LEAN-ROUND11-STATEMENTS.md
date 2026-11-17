# Round 11 full statements and axiom audits

All six theorems are model/oracle-interpreter mathematics. No source or cryptographic premise is discharged.

## AspisRRMaterializedLog.lean

```lean
import AspisRRGhostTable

/-! Charged fixed-address ghost completion. Materialization reads are ordinary
reads, retained in the exact log given to any observer (including a cut-based
extractor). This does not identify the later provider's adaptive addresses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.MaterializedLog
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.GhostTable
variable {I A O : Type}

/-- Read in the specified order, including duplicates and cached reads. -/
def readThen : List I → (List A → Program I A O) → Program I A O
  | [], k => k []
  | i::is, k => .ask i (fun a => readThen is (fun answers => k (a::answers)))

theorem eval_readThen (is : List I) (k : List A → Program I A O) (H : I → A) :
    eval H (readThen is k) =
      (is.map (fun i => (i,H i)) ++ (eval H (k (is.map H))).1,
        (eval H (k (is.map H))).2) := by
  induction is generalizing k with
  | nil => simp [readThen]
  | cons i is ih => simp [readThen, eval, ih]

/-- One charge per materialization, without distinct-address accounting. -/
theorem readThen_cost (is : List I) (k : List A → Program I A O)
    (H : I → A) :
    (eval H (readThen is k)).1.length =
      is.length + (eval H (k (is.map H))).1.length := by
  rw [eval_readThen]
  simp only [List.length_append, List.length_map]

/-- Joint transport to a causal ordinary-oracle program. score receives the
FULL combined log: installation reads, then k (which may contain A, verifier
and extractor continuations). An arbitrary cut/lookup can be part of score.
No claim of equality after removing the installation prefix is made. -/
theorem charged_completion [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A]
    (reserved : Finset I) (t : Table I A)
    (fresh : ∀ i ∈ reserved, t i = none)
    (order : List reserved) (k : List A → Program I A O)
    (score : View I A O → ℚ) :
    mean (fun H => mean (fun labels : reserved → A =>
      let v := eval (complete t (splice reserved H labels)) (k (order.map labels))
      score (order.map (fun i => (i.val,labels i)) ++ v.1,v.2))) =
    mean (fun H => score (eval (complete t H) (readThen (order.map Subtype.val) k))) := by
  have h := completion_law reserved t fresh (fun H labels =>
    let v := eval H (k (order.map labels))
    score (order.map (fun i => (i.val,labels i)) ++ v.1,v.2))
  rw [h]
  apply mean_congr
  intro H
  rw [eval_readThen]
  simp only [List.map_map, Function.comp_def]

/-- The charged program itself has the ordinary lazy law at the saved cache.
This is the law needed before any KS specialization; the cache must itself
come from the actual combined prefix. -/
theorem charged_lazy_completion [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A]
    (reserved : Finset I) (t : Table I A)
    (fresh : ∀ i ∈ reserved, t i = none)
    (order : List reserved) (k : List A → Program I A O)
    (score : View I A O → ℚ) :
    mean (fun H => mean (fun labels : reserved → A =>
      let v := eval (complete t (splice reserved H labels)) (k (order.map labels))
      score (order.map (fun i => (i.val,labels i)) ++ v.1,v.2))) =
    lazyMean (readThen (order.map Subtype.val) k) t score := by
  rw [charged_completion reserved t fresh order k score]
  exact exact_oracle_law _ _ _

#check @charged_lazy_completion
#print axioms charged_lazy_completion
#check @eval_readThen
#print axioms eval_readThen
#check @readThen_cost
#print axioms readThen_cost
#check @charged_completion
#print axioms charged_completion
end AspisRR.MaterializedLog
end
```

Compiler-expanded statements and axiom audit:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/objs:/home/dombarker/project-offloads/future-version-20261111/p0/bind/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
d9997d26cb1483f47efd15d9adfa87139bc9b7b5c92d5f17c3fa04460e328864  /home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRRMaterializedLog.lean
@charged_lazy_completion : ∀ {I A O : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [inst_2 : Fintype A]
  [Nonempty A] (reserved : Finset I) (t : Table I A),
  (∀ i ∈ reserved, t i = none) →
    ∀ (order : List ↥reserved) (k : List A → Program I A O) (score : View I A O → ℚ),
      (mean fun H =>
          mean fun labels =>
            have v := eval (complete t (splice reserved H labels)) (k (List.map labels order));
            score (List.map (fun i => (↑i, labels i)) order ++ v.1, v.2)) =
        lazyMean (readThen (List.map Subtype.val order) k) t score
'AspisRR.MaterializedLog.charged_lazy_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
@eval_readThen : ∀ {I A O : Type} (is : List I) (k : List A → Program I A O) (H : I → A),
  eval H (readThen is k) =
    (List.map (fun i => (i, H i)) is ++ (eval H (k (List.map H is))).1, (eval H (k (List.map H is))).2)
'AspisRR.MaterializedLog.eval_readThen' depends on axioms: [propext]
@readThen_cost : ∀ {I A O : Type} (is : List I) (k : List A → Program I A O) (H : I → A),
  (eval H (readThen is k)).1.length = is.length + (eval H (k (List.map H is))).1.length
'AspisRR.MaterializedLog.readThen_cost' depends on axioms: [propext]
@charged_completion : ∀ {I A O : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [inst_2 : Fintype A] [Nonempty A]
  (reserved : Finset I) (t : Table I A),
  (∀ i ∈ reserved, t i = none) →
    ∀ (order : List ↥reserved) (k : List A → Program I A O) (score : View I A O → ℚ),
      (mean fun H =>
          mean fun labels =>
            have v := eval (complete t (splice reserved H labels)) (k (List.map labels order));
            score (List.map (fun i => (↑i, labels i)) order ++ v.1, v.2)) =
        mean fun H => score (eval (complete t H) (readThen (List.map Subtype.val order) k))
'AspisRR.MaterializedLog.charged_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRRStoppedLog.lean

```lean
import AspisRRMaterializedLog

/-! Charged ghost completion after an actual chronological prefix. The exact
prefix and materialization log enter score. Conflict is an explicit failure
arm, rather than a cache overwrite or an uncharged conditioning event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.MaterializedLog
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.GhostTable AspisRR.LazyContext
variable {I A O R : Type} [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A]

theorem stopped_charged_log (pre : Program I A O) (t : Table I A)
    (reserve : View I A O → Finset I)
    (order : (r : View I A O) → List (reserve r))
    (k : View I A O → List A → Program I A R)
    (score : View I A O → View I A R → ℚ)
    (failure : View I A O → ℚ) :
    lazyMean pre t (fun r =>
      if _hf : ∀ i ∈ reserve r, finalTable t r.1 i = none then
        mean (fun H => mean (fun labels : reserve r → A =>
          let v := eval (complete (finalTable t r.1) (splice (reserve r) H labels))
            (k r ((order r).map labels))
          score r (r.1 ++ (order r).map (fun i => (i.val,labels i)) ++ v.1,v.2)))
      else failure r) =
    lazyMean pre t (fun r =>
      if _hf : ∀ i ∈ reserve r, finalTable t r.1 i = none then
        lazyMean (readThen ((order r).map Subtype.val) (k r)) (finalTable t r.1)
          (fun v => score r (r.1 ++ v.1,v.2))
      else failure r) := by
  apply congrArg (lazyMean pre t)
  funext r
  split <;> rename_i hf
  · simpa only [List.append_assoc] using charged_lazy_completion (reserve r)
      (finalTable t r.1) hf (order r) (k r) (fun v => score r (r.1 ++ v.1,v.2))
  · rfl

omit [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A] in
/-- Exact total log charge, retaining the prefix, every materialization
(including repeated/cached addresses), and every continuation read. -/
theorem joined_log_cost (before : List (I × A)) (order : List I)
    (k : List A → Program I A R) (H : I → A) :
    (before ++ (eval H (readThen order k)).1).length =
      before.length + order.length + (eval H (k (order.map H))).1.length := by
  simp only [List.length_append, readThen_cost, Nat.add_assoc]

#check @joined_log_cost
#print axioms joined_log_cost
#check @stopped_charged_log
#print axioms stopped_charged_log
end AspisRR.MaterializedLog
end
```

Compiler-expanded statements and axiom audit:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/objs:/home/dombarker/project-offloads/future-version-20261111/p0/bind/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
21d0dd2c9eac58a567865599845a093f67c0c7d17daf66f6345f8e78d924ecd8  /home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRRStoppedLog.lean
@joined_log_cost : ∀ {I A R : Type} (before : List (I × A)) (order : List I) (k : List A → Program I A R) (H : I → A),
  (before ++ (eval H (readThen order k)).1).length =
    before.length + order.length + (eval H (k (List.map H order))).1.length
'AspisRR.MaterializedLog.joined_log_cost' depends on axioms: [propext]
@stopped_charged_log : ∀ {I A O R : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [inst_2 : Fintype A] [Nonempty A]
  (pre : Program I A O) (t : Table I A) (reserve : View I A O → Finset I) (order : (r : View I A O) → List ↥(reserve r))
  (k : View I A O → List A → Program I A R) (score : View I A O → View I A R → ℚ) (failure : View I A O → ℚ),
  (lazyMean pre t fun r =>
      if _hf : ∀ i ∈ reserve r, finalTable t r.1 i = none then
        mean fun H =>
          mean fun labels =>
            have v :=
              eval (complete (finalTable t r.1) (splice (reserve r) H labels)) (k r (List.map labels (order r)));
            score r (r.1 ++ List.map (fun i => (↑i, labels i)) (order r) ++ v.1, v.2)
      else failure r) =
    lazyMean pre t fun r =>
      if _hf : ∀ i ∈ reserve r, finalTable t r.1 i = none then
        lazyMean (readThen (List.map Subtype.val (order r)) (k r)) (finalTable t r.1) fun v => score r (r.1 ++ v.1, v.2)
      else failure r
'AspisRR.MaterializedLog.stopped_charged_log' depends on axioms: [propext, Classical.choice, Quot.sound]
```
