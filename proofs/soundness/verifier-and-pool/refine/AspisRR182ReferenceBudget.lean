import AspisRR182PublicLaw

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round182
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

def inputQ (inputs : List Bytes) : Nat := inputs.toFinset.card
def inputW (inputs : List Bytes) : Nat := ∑ input ∈ inputs.toFinset, (input.length - 31)

theorem inputQ_log (log : List (Bytes × State)) :
    inputQ (log.map Prod.fst) = firstReads emptyTable log := by
  rw [AllAddressCollisionTrace.firstReads_eq_card_finiteSupport]
  simp [inputQ,emptyTable]

theorem inputW_log (log : List (Bytes × State)) :
    inputW (log.map Prod.fst) = Round178.distinctW log := by
  simp [inputW,Round178.distinctW,Round178.distinctLog,Round133.W,Round167.inputReads,
    Round133.QueryOrigin,Round80.NonHonest,List.filter_map,List.filter_true,
    List.map_map,Function.comp_def,Finset.sum_map_toList]

theorem inputQ_mono (xs ys : List Bytes) (sub : ∀ x ∈ xs, x ∈ ys) : inputQ xs ≤ inputQ ys := by
  apply Finset.card_le_card
  intro x mem
  exact List.mem_toFinset.mpr (sub x (List.mem_toFinset.mp mem))

theorem inputW_mono (xs ys : List Bytes) (sub : ∀ x ∈ xs, x ∈ ys) : inputW xs ≤ inputW ys := by
  unfold inputW
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x mem
    exact List.mem_toFinset.mpr (sub x (List.mem_toFinset.mp mem))
  · intros; omega

/-- A public reference can stop at its own quantitative cap. This construction
has no private argument and imposes no restriction on the original suffix. -/
def budgetReference {O : Type} (Q W : Nat) (seen : List Bytes) :
    Program Bytes State O → Program Bytes State (Option O)
  | .done o => .done (some o)
  | .ask input next =>
    if inputQ (seen ++ [input]) ≤ Q ∧ inputW (seen ++ [input]) ≤ W then
      .ask input fun answer => budgetReference Q W (seen ++ [input]) (next answer)
    else .done none

theorem budget_reference_cap {O : Type} (Q W : Nat) (seen : List Bytes)
    (p : Program Bytes State O) (H : Bytes → State)
    (initial : inputQ seen ≤ Q ∧ inputW seen ≤ W) :
    inputQ (seen ++ (eval H (budgetReference Q W seen p)).1.map Prod.fst) ≤ Q ∧
    inputW (seen ++ (eval H (budgetReference Q W seen p)).1.map Prod.fst) ≤ W := by
  induction p generalizing seen with
  | done o => simpa only [budgetReference,eval,List.map_nil,List.append_nil] using initial
  | ask input next ih =>
    unfold budgetReference
    split
    · rename_i permitted
      simpa only [eval,List.map_cons,List.append_assoc,List.singleton_append] using
        ih (H input) (seen ++ [input]) permitted
    · simpa only [eval,List.map_nil,List.append_nil] using initial

/-- On an execution within the original budgets, the wrapper retains the
whole original log and output, including every terminal-verifier query. -/
theorem budget_reference_preserves {O : Type} (Q W : Nat) (seen : List Bytes)
    (p : Program Bytes State O) (H : Bytes → State)
    (budget : inputQ (seen ++ (eval H p).1.map Prod.fst) ≤ Q ∧
      inputW (seen ++ (eval H p).1.map Prod.fst) ≤ W) :
    eval H (budgetReference Q W seen p) = ((eval H p).1,some (eval H p).2) := by
  induction p generalizing seen with
  | done o => rfl
  | ask input next ih =>
    have sub : ∀ x ∈ seen ++ [input], x ∈ seen ++ (eval H (.ask input next)).1.map Prod.fst := by
      intro x mem
      rcases List.mem_append.mp mem with old | current
      · exact List.mem_append_left _ old
      · cases List.mem_singleton.mp current
        exact List.mem_append_right _ List.mem_cons_self
    have permitted : inputQ (seen ++ [input]) ≤ Q ∧ inputW (seen ++ [input]) ≤ W :=
      ⟨(inputQ_mono _ _ sub).trans budget.1,(inputW_mono _ _ sub).trans budget.2⟩
    rw [budgetReference,if_pos permitted]
    have tailBudget : inputQ ((seen ++ [input]) ++ (eval H (next (H input))).1.map Prod.fst) ≤ Q ∧
        inputW ((seen ++ [input]) ++ (eval H (next (H input))).1.map Prod.fst) ≤ W := by
      simpa only [eval,List.map_cons,List.append_assoc,List.singleton_append] using budget
    simp only [eval,ih (H input) (seen ++ [input]) tailBudget]

theorem reference_budgets {O : Type} (Q W : Nat) (p : Program Bytes State O)
    (base : Table Bytes State) (H : Bytes → State) :
    firstReads emptyTable (eval (complete base H) (budgetReference Q W [] p)).1 ≤ Q ∧
    Round178.distinctW (eval (complete base H) (budgetReference Q W [] p)).1 ≤ W := by
  have h := budget_reference_cap Q W [] p (complete base H)
    (by simp [inputQ,inputW])
  simpa only [List.nil_append,inputQ_log,inputW_log] using h

theorem reference_preserves_budgeted_suffix {O : Type} (Q W : Nat)
    (p : Program Bytes State O) (H : Bytes → State)
    (budget : firstReads emptyTable (eval H p).1 ≤ Q ∧ Round178.distinctW (eval H p).1 ≤ W) :
    eval H (budgetReference Q W [] p) = ((eval H p).1,some (eval H p).2) := by
  apply budget_reference_preserves
  simpa only [List.nil_append,inputQ_log,inputW_log] using budget

/-- The three-term kernel applies to the capped independent reference with
exactly Q and W. No premise about its post-guard continuation is needed. -/
theorem budget_reference_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State) :
    mean (fun values : Fin M → State => lazyMean (budgetReference Q W [] p) base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round177.danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 := by
  apply Round178.reference_first_three_term
  · exact fun H => (reference_budgets Q W p base H).2
  · exact fun H => (reference_budgets Q W p base H).1

#print axioms inputQ_log
#print axioms inputW_log
#print axioms inputQ_mono
#print axioms inputW_mono
#print axioms budget_reference_cap
#print axioms budget_reference_preserves
#print axioms reference_budgets
#print axioms reference_preserves_budgeted_suffix
#print axioms budget_reference_three_term
end AspisRR.Round182
end
