import AspisRR181Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round181
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] productMean chronologicalMean phaseProgram
  Round174.twoCallProgram Round174.stagedTable mean

theorem first_reads_subset (small large : List (Bytes × State))
    (included : ∀ input ∈ small.map Prod.fst, input ∈ large.map Prod.fst) :
    firstReads emptyTable small ≤ firstReads emptyTable large := by
  rw [AllAddressCollisionTrace.firstReads_eq_card_finiteSupport,
    AllAddressCollisionTrace.firstReads_eq_card_finiteSupport]
  apply Finset.card_le_card
  intro input mem
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
    (included input (List.mem_toFinset.mp (Finset.mem_filter.mp mem).1)),rfl⟩

theorem first_reads_append_right (before after : List (Bytes × State)) :
    firstReads emptyTable after ≤ firstReads emptyTable (before ++ after) := by
  apply first_reads_subset after (before ++ after)
  intro input mem
  rw [List.map_append]
  exact List.mem_append_right _ mem

/-- Suffix tests count every distinct suffix input from emptyTable, including
inputs already installed or read by the honest prefix. -/
theorem captured_suffix_queries {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    firstReads emptyTable
      (eval H (Round174.twoCallProgram tape (fun l r => Round87.capture (post l r)))).2.1 ≤
    firstReads emptyTable (eval H (Round174.twoCallProgram tape post)).1 := by
  simp only [Round174.two_call_eval,Round87.capture_eval]
  exact first_reads_append_right _ _

theorem phase_suffix_query_budget {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (Q : Nat) (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (H : Bytes → State) :
    firstReads emptyTable (eval (complete (Round174.stagedTable coins salt labels) H)
      (phaseProgram coins salt (fun l r => Round87.capture (post l r)))).2.1 ≤ Q := by
  rw [staged_phase_eval coins salt labels good]
  exact (captured_suffix_queries _ post _).trans (budget _)

/-- The exact two reference-test ledgers on the product's suffix: Q counts
distinct addresses, W counts their windows, and both tree markers remain. -/
theorem product_suffix_budgets {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => (firstReads emptyTable (joinedSuffixView p l m r z).2.1 : ℚ)) ≤ Q ∧
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => (distinctW (joinedSuffixView p l m r z).2.1 : ℚ)) ≤ W := by
  exact ⟨product_ledger_bound coins salt labels post (fun v => firstReads emptyTable v.2.1) Q
      (phase_suffix_query_budget coins salt labels good post Q queries),
    (product_budgets coins salt labels good post W Q queries windows).2⟩

theorem product_suffix_no_overshoot {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => if Q < firstReads emptyTable (joinedSuffixView p l m r z).2.1
        then (1:ℚ) else 0) = 0 ∧
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => if W < distinctW (joinedSuffixView p l m r z).2.1
        then (1:ℚ) else 0) = 0 := by
  exact ⟨product_ledger_no_overshoot coins salt labels post
      (fun v => firstReads emptyTable v.2.1) Q
      (phase_suffix_query_budget coins salt labels good post Q queries),
    (product_budget_no_overshoot coins salt labels good post W Q queries windows).2⟩

#print axioms first_reads_subset
#print axioms captured_suffix_queries
#print axioms phase_suffix_query_budget
#print axioms product_suffix_budgets
#print axioms product_suffix_no_overshoot
end AspisRR.Round181
end
