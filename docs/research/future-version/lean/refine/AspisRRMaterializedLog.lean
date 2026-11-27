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
