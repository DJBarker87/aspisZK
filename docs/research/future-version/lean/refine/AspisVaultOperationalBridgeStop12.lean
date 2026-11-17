import AspisVaultTraceComplete6

/-! Round 12 STOP: the named non-Pool contract has no completeness clause.
A raw-complete, successful non-Pool root can have a nonempty child occurrence
list while its Root13 evidence uses []. This is a countermodel to the proposed
inference from the current interfaces, not a physical validator execution.
No new runtime hypothesis or decoder relation is installed. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.BridgeStop12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open Trace6

/-- Fixed interpretations for this interface test; no arbitrary-effect premise. -/
def identityExec12 : Exec6 := fun _ s => some s

def testRoot12 (ix child : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState) : Execution21 :=
  .call ix infos [] state state true
    (.call child infos [] state state true (.atom state state))

/-- All non-Pool semantic projections really are satisfiable on the empty
observation list. Neither initial/canonical domain satisfiability is assumed. -/
theorem empty_nonPool_evidence12
    (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (ix child : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState)
    (different : ix.program_id ≠ pool) :
    Root13 pool token mint pda key initial (testRoot12 ix child infos state) [] := by
  apply Root13.nonPool (program := ix.program_id)
  · simp [AspisContracts.SPL_LEGACY_EXEC21.custodySplit11]
  · simp [AspisContracts.RUNTIME_CUSTODY21.custodySplit11]
  · simp [AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11]
  · exact different
  · simp
  · rfl

/-- The very SAME tree, including its child, is observed and validator.
Its raw recursive execution and endpoint conditions hold, not merely endpoints. -/
theorem complete_testRoot12 (ix child : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState) :
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq identityExec12
      (testRoot12 ix child infos state) (testRoot12 ix child infos state) := by
  exact ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

/-- Nonempty CHILD content, even when the top-level occurrence is excluded. -/
theorem missing_child12 (ix child : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState) :
    (occurrences6 [0] [ix.program_id]
      (.call child infos [] state state true (.atom state state))).length = 1 ∧
    (occurrences6 [] [] (testRoot12 ix child infos state)).length = 2 := by
  exact ⟨rfl,rfl⟩

/-- Counterexample to occurrence-completeness of Root13's non-Pool events,
even in the presence of the requested raw complete-trace row. The mismatch
persists whether one counts the root or only its child (missing_child12). -/
theorem no_operational_bridge12
    (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (ix child : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState)
    (different : ix.program_id ≠ pool) :
    ∃ root : Execution21,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq identityExec12 root root ∧
      Root13 pool token mint pda key initial root [] ∧ root.RootSuccess ∧
      (occurrences6 [] [] root).length = 2 := by
  exact ⟨testRoot12 ix child infos state,complete_testRoot12 ix child infos state,
    empty_nonPool_evidence12 pool token mint pda key initial ix child infos state different,
    rfl,rfl⟩

/-- The counterexample also survives the selected-vault filter whenever the
chosen child instruction mentions that key. This is test instruction data,
not an extra premise proposed for a release bridge. -/
theorem selected_vault_counterexample12
    (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (ix child : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState)
    (different : ix.program_id ≠ pool)
    (touch : ∃ m ∈ child.accounts.val, m.pubkey = key) :
    ∃ root : Execution21,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq identityExec12 root root ∧
      Root13 pool token mint pda key initial root [] ∧ root.RootSuccess ∧
      vaultOccurrences6 key root ≠ [] := by
  classical
  refine ⟨testRoot12 ix child infos state,complete_testRoot12 ix child infos state,
    empty_nonPool_evidence12 pool token mint pda key initial ix child infos state different,
    rfl,?_⟩
  have member : (⟨[0],(child,[ix.program_id]),state,state⟩ : Occurrence6) ∈
      vaultOccurrences6 key (testRoot12 ix child infos state) := by
    apply List.mem_filter.mpr
    constructor
    · simp [testRoot12,occurrences6]
    · simpa only [decide_eq_true_eq,touches6] using touch
  intro empty
  rw [empty] at member
  exact List.not_mem_nil member

/-- A fixed validator DOES determine the raw tree. This equality cannot link
that tree to the independent source log or Step11 list. -/
theorem fixed_validator_unique12 (writes : Writes6) (exec : Exec6)
    (validator first second : Execution21)
    (a : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator first)
    (b : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator second) :
    first = second := a.1.trans b.1.symm

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @empty_nonPool_evidence12
#check @complete_testRoot12
#check @missing_child12
#check @no_operational_bridge12
#check @selected_vault_counterexample12
#check @fixed_validator_unique12
#print axioms empty_nonPool_evidence12
#print axioms complete_testRoot12
#print axioms missing_child12
#print axioms no_operational_bridge12
#print axioms selected_vault_counterexample12
#print axioms fixed_validator_unique12
end AspisRefine.Pool.VaultCons.BridgeStop12
end
