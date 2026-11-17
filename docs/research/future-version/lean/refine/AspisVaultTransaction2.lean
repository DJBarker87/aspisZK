import AspisVaultInvariant
import AspisStateRuntime6

/-! Round 2. Status: target not yet established.
The STATE rows are imported, never redefined. RuntimeFaithful31's adopted
account-fold clause is distinct from VaultConfig.RuntimeFaithful31's older
configuration-effect trace. No implication between them is assumed here. -/
namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

/-- Every failed transaction, including an outer abort without a returned
source log, preserves the configuration projection under the named pending
RuntimeAtomic6. No source-success or returned-execution premise is used. -/
theorem failed_transaction_configuration
    (transaction : Transaction21)
    (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
    (failed : transaction.committed = false)
    (read : PhysicalAccountState → Image) (tokenProgram pda : solana_pubkey.Pubkey)
    (base : Configured tokenProgram pda (read transaction.before)) :
    Configured tokenProgram pda (read transaction.after) := by
  rw [runtimeAtomic6 failed]
  exact base

/-- Interface diagnostic, not a validator counterexample: even for an
arbitrary NONEMPTY successful root list, its endpoint rows and threading do
not constrain transaction preprocessing. Replacing BEFORE preserves all roots,
their source equations, primitive interpretations, entry/tentative threading,
and the committed endpoint. RuntimeAtomic6 is vacuous on this domain.
Thus root endpoint equalities alone cannot connect a checked BEFORE base to
ENTRY. Actual preprocessing semantics must supply that connection. -/
theorem committed_before_unconstrained
    (transaction : Transaction21) (committed : transaction.committed = true)
    (before : PhysicalAccountState) :
    ∃ altered : Transaction21,
      altered.before = before ∧
      altered.instructions = transaction.instructions ∧
      altered.entry = transaction.entry ∧
      altered.tentative = transaction.tentative ∧
      altered.after = transaction.after ∧
      altered.committed = true ∧
      AspisContracts.RuntimeAtomic6 altered ∧
      (Thread21 altered.instructions altered.entry altered.tentative ↔
        Thread21 transaction.instructions transaction.entry transaction.tentative) := by
  refine ⟨{ transaction with before := before }, rfl, rfl, rfl, rfl, rfl,
    committed, ?_, Iff.rfl⟩
  intro failed
  change transaction.committed = false at failed
  rw [committed] at failed
  cases failed

#check @failed_transaction_configuration
#print axioms failed_transaction_configuration
#check @committed_before_unconstrained
#print axioms committed_before_unconstrained
end AspisRefine.Pool.VaultConfig
