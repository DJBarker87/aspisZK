import E2EHarvestRootSlots
import E2EPortHG1MorningDispatchBudget
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G3
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.InvocationEnv7 AspisE2E.OracleRow
open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.G1.DispatchBudget

private theorem sum_marked (xs : List Bool) {n : Nat} (same : xs.length = n)
    (f : Fin n → Nat) (cap : ∀ i, f i ≤ 64)
    (off : ∀ i, xs[i.val]? = some false → f i = 0) :
    (∑ i, f i) ≤ 64 * xs.countP id := by
  subst n
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length + 1), f i) ≤ _
    rw [Fin.sum_univ_succ]
    have tail := ih (fun i => f i.succ) (fun i => cap i.succ)
      (fun i h => off i.succ (by simpa only [Fin.val_succ, List.getElem?_cons_succ] using h))
    have head := cap 0
    cases x with
    | true =>
      simp only [List.countP_cons, id_eq, ite_true]
      omega
    | false =>
      rw [off 0 (by rfl), Nat.zero_add]
      simpa using tail

/-- Only nested Pool positions need a stack observation. No matching
by value, no reliance on success, commit or unique arguments. -/
def nestedDepth (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7) : Prop :=
  ∀ i, (poolMarkers pool ts)[i.val]? = some false →
    ∃ height top, (env i).stackHeight = .ok height ∧
      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ height ≠ top

theorem dispatch_sum (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7)
    (depth : nestedDepth pool ts env) :
    (∑ i, dispatchAllowance (env i) (observedPoolAttempts pool ts)[i.val]) ≤
      64 * (topPool pool ts).length := by
  obtain ⟨same, roots, _⟩ := marker_account pool ts
  rw [← roots]
  apply sum_marked _ same
  · intro i
    cases (observedPoolAttempts pool ts)[i.val] <;> simp [dispatchAllowance]
    split <;> omega
  · intro i child
    obtain ⟨h,t,stack,top,ne⟩ := depth i child
    cases (observedPoolAttempts pool ts)[i.val] with
    | atom => rfl
    | seq => rfl
    | call => exact nested_dispatchAllowance_zero _ _ _ _ _ _ _ _ h t stack top ne

theorem source_prefix_of_stack (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7)
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (own Q_P K : Nat) (cap : own ≤ Q_P)
    (roots : (topPool pool ts).length ≤ K) (depth : nestedDepth pool ts env) :
    sourcePrefixWithin sp pool ts env own (Q_P + 284*K) := by
  apply observed_retained_source_dispatch_budget sp pool ts env chunks own Q_P K cap
  exact (dispatch_sum pool ts env depth).trans (by omega)

#print axioms dispatch_sum
#print axioms source_prefix_of_stack
end AspisE2E.PortH.G3
