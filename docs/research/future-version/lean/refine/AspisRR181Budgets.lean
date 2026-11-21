import AspisRR180Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round181
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] perfect program Round174.stagedTable fixedLeaf mean
  phaseProgram blocksProgram Round174.twoCallProgram productMean chronologicalMean

/-- The first-read ledger starts at the original empty table, even after
pre-sampling. Capture preserves every issued read. -/
theorem phase_query_budget {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (Q : Nat) (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (H : Bytes → State) :
    firstReads emptyTable (eval (complete (Round174.stagedTable coins salt labels) H)
      (phaseProgram coins salt (fun l r => Round87.capture (post l r)))).1 ≤ Q := by
  rw [staged_phase_eval coins salt labels good,captured_suffix_log]
  exact budget _

/-- This is the original distinct-window budget on the captured suffix,
including all verifier reads, rather than on the honest prefix. -/
theorem phase_window_budget {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (W : Nat) (budget : ∀ H, distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H : Bytes → State) :
    distinctW (eval (complete (Round174.stagedTable coins salt labels) H)
      (phaseProgram coins salt (fun l r => Round87.capture (post l r)))).2.1 ≤ W := by
  rw [staged_phase_eval coins salt labels good]
  exact budget _

/-- Transfer a quantitative ledger to the in-place product submeasure.
Both original PartialFresh indicators remain in productMean. -/
theorem product_ledger_bound {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O)
    (ledger : View Bytes State (View Bytes State O) → Nat) (cap : Nat)
    (budget : ∀ H, ledger (eval (complete (Round174.stagedTable coins salt labels) H)
      (phaseProgram coins salt (fun l r => Round87.capture (post l r)))) ≤ cap) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => (ledger (joinedSuffixView p l m r z) : ℚ)) ≤ cap := by
  rw [← staged_interleaved_product,← blocks_indicator_law]
  apply Round102.lazyMean_bound
  intro H
  split
  · change (ledger (blocksView (eval (complete (Round174.stagedTable coins salt labels) H)
      (blocksProgram coins salt (fun l r => Round87.capture (post l r)))).2) : ℚ) ≤ cap
    rw [blocks_eval]
    exact_mod_cast budget H
  · positivity

/-- No overshoot has positive product submass. This is stronger than an
expectation bound and does not remove either chronological tree indicator. -/
theorem product_ledger_no_overshoot {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O)
    (ledger : View Bytes State (View Bytes State O) → Nat) (cap : Nat)
    (budget : ∀ H, ledger (eval (complete (Round174.stagedTable coins salt labels) H)
      (phaseProgram coins salt (fun l r => Round87.capture (post l r)))) ≤ cap) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => if cap < ledger (joinedSuffixView p l m r z) then (1:ℚ) else 0) = 0 := by
  rw [← staged_interleaved_product,← blocks_indicator_law]
  trans lazyMean (blocksProgram coins salt (fun l r => Round87.capture (post l r)))
    (Round174.stagedTable coins salt labels) (fun _ => (0:ℚ))
  · apply Round102.lazyMean_eval_congr
    intro H
    split
    · change (if cap < ledger (blocksView (eval (complete (Round174.stagedTable coins salt labels) H)
        (blocksProgram coins salt (fun l r => Round87.capture (post l r)))).2)
        then (1:ℚ) else 0) = 0
      rw [blocks_eval,if_neg (Nat.not_lt.mpr (budget H))]
    · rfl
  · exact lazyMean_const _ _ _

/-- The two budgets in InterleavedKernelTarget transported to the product
form as inequalities. No additional premise on the suffix is introduced. -/
theorem product_budgets {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => (firstReads emptyTable (joinedSuffixView p l m r z).1 : ℚ)) ≤ Q ∧
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => (distinctW (joinedSuffixView p l m r z).2.1 : ℚ)) ≤ W := by
  exact ⟨product_ledger_bound coins salt labels post (fun v => firstReads emptyTable v.1) Q
      (phase_query_budget coins salt labels good post Q queries),
    product_ledger_bound coins salt labels post (fun v => distinctW v.2.1) W
      (phase_window_budget coins salt labels good post W windows)⟩

theorem product_budget_no_overshoot {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => if Q < firstReads emptyTable (joinedSuffixView p l m r z).1
        then (1:ℚ) else 0) = 0 ∧
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => if W < distinctW (joinedSuffixView p l m r z).2.1
        then (1:ℚ) else 0) = 0 := by
  exact ⟨product_ledger_no_overshoot coins salt labels post (fun v => firstReads emptyTable v.1) Q
      (phase_query_budget coins salt labels good post Q queries),
    product_ledger_no_overshoot coins salt labels post (fun v => distinctW v.2.1) W
      (phase_window_budget coins salt labels good post W windows)⟩

#print axioms phase_query_budget
#print axioms phase_window_budget
#print axioms product_ledger_bound
#print axioms product_ledger_no_overshoot
#print axioms product_budgets
#print axioms product_budget_no_overshoot
end AspisRR.Round181
end
