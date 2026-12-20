import E2EPortHL5NightVaultEffect
import AspisNativePhysicalSeq

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat
open Aeneas Aeneas.Std AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13

/-- The two physical boundaries of an identified transaction in the same
ordered history. The prefix ends before preprocessing the selected transaction. -/
theorem transactions_at_split (pre : List ObservedTransaction13)
    {t : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : Transactions13 (pre ++ t :: rest) before after) :
    Transactions13 pre before t.1.before ∧ Transactions13 rest t.1.after after := by
  induction pre generalizing before with
  | nil => exact ⟨h.1.symm, h.2⟩
  | cons a pre ih =>
    obtain ⟨first, tail⟩ := h
    obtain ⟨left, right⟩ := ih tail
    exact ⟨⟨first, left⟩, right⟩

private theorem tx_head_entry {t : Transaction21} {root : Execution21} {tail : List Execution21}
    (insts : t.instructions = root :: tail)
    (h : Thread21 t.instructions t.entry t.tentative) : root.pre = t.entry := by
  rw [insts] at h
  cases h with
  | cons _ _ _ _ hp _ => exact hp

private theorem transaction_tail_frame {steps : List Execution21} {start finish : PhysicalAccountState}
    (h : Thread21 steps start finish) (key : PK)
    (frame : ∀ e ∈ steps, e.post key = e.pre key) :
    finish key = start key := by
  induction h with
  | nil => rfl
  | cons e es b a hp _ ih =>
    rw [ih (fun f hf => frame f (List.mem_cons_of_mem _ hf)),
      frame e (List.mem_cons_self ..), hp]

/-- The first root cannot create a fresh System-owned vault already subject
to the funded Pool-vault invariant at the start of the same transaction.
Preprocessing preserves ownership, including when fees change balances. -/
theorem fresh_vault_excluded_at_first_transaction
    {t : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState} {root : Execution21} {tail : List Execution21}
    {pool sys key : PK} (distinct : pool ≠ sys)
    (history : Transactions13 (t :: rest) before after)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 sys t.1)
    (insts : t.1.instructions = root :: tail)
    (thread : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (emptyAtRoot : root.pre key = empty sys)
    (entryVault : NativeVaultShape pool (before key)) : False := by
  have horigin : t.1.before = before := history.1
  have hown := (preprocess.2 key).1
  rw [← tx_head_entry insts thread, emptyAtRoot, horigin, entryVault.1] at hown
  exact distinct hown.symm

/-- The positive rent premise also excludes a fresh empty entry whenever
the selected root's vault record is identified with the campaign entry. -/
theorem fresh_vault_excluded_at_campaign_entry {before : PhysicalAccountState}
    {root : Execution21} {sys key : PK} {rentMin : Nat}
    (same : root.pre key = before key) (fresh : root.pre key = empty sys)
    (positive : 0 < rentMin) (rent : rentMin ≤ (before key).copied_lamports.val) : False := by
  rw [← same, fresh] at rent
  change rentMin ≤ 0 at rent
  exact Nat.not_lt_of_ge rent positive

/-- Commit the reached creation result through the remaining instructions
of the same transaction and start the rest of the same history there.
An empty instruction tail needs no separate preservation evidence. -/
theorem fresh_vault_committed_suffix
    {t : ObservedTransaction13} {pre rest : List ObservedTransaction13}
    {before after : PhysicalAccountState} {root : Execution21} {tail : List Execution21}
    {pool key : PK} {funding : U64} {rentMin : Nat}
    (history : Transactions13 (pre ++ t :: rest) before after)
    (committed : t.1.committed = true)
    (insts : t.1.instructions = root :: tail)
    (thread : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (tailFrame : ∀ e ∈ tail, e.post key = e.pre key)
    (created : root.post key = vaultCopy pool funding)
    (rent : rentMin ≤ funding.val) :
    Transactions13 pre before t.1.before ∧ Transactions13 rest t.1.after after ∧
    t.1.after key = vaultCopy pool funding ∧
    NativeVaultSolvency pool rentMin 0 (t.1.after key) := by
  obtain ⟨hprefix, hsuffix⟩ := transactions_at_split pre history
  have htentative : t.1.tentative key = root.post key := by
    rw [insts] at thread
    cases thread with
    | cons _ _ _ _ _ ht => exact transaction_tail_frame ht key tailFrame
  have physical : t.1.after key = vaultCopy pool funding := by
    simpa only [Transaction21.after, committed, ite_true, created] using htentative
  have shape : NativeVaultShape pool (t.1.after key) := by
    rw [physical]
    exact ⟨rfl, rfl⟩
  have hRent : rentMin ≤ (t.1.after key).copied_lamports.val := by
    rwa [physical]
  exact ⟨hprefix, hsuffix, physical, native_vault_init_solvent _ _ _ shape hRent⟩

/-- Use the funded committed cut to run the existing native solvency
induction on the suffix, while retaining the selected vault key. -/
theorem fresh_vault_suffix_solvency
    {t : ObservedTransaction13} {pre rest : List ObservedTransaction13}
    {before after : PhysicalAccountState} {root : Execution21} {tail : List Execution21}
    {pool key : PK} {funding : U64} {rentMin finalOut : Nat}
    (history : Transactions13 (pre ++ t :: rest) before after)
    (committed : t.1.committed = true)
    (insts : t.1.instructions = root :: tail)
    (thread : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (tailFrame : ∀ e ∈ tail, e.post key = e.pre key)
    (created : root.post key = vaultCopy pool funding)
    (rent : rentMin ≤ funding.val) (positive : 0 < rentMin)
    {deltas : List (Nat × Nat)}
    (ledger : NativeDeltaLedgerThread deltas 0 finalOut)
    (classes : List.Forall₂ (fun tx dw => NativeObservedTxClass pool key rentMin tx dw.1 dw.2) rest deltas) :
    NativeVaultSolvency pool rentMin finalOut (after key) ∧
    finalOut + sumWithdrawn deltas = sumDeposited deltas ∧
    funding.val + sumDeposited deltas * NATIVE_SOL_UNIT ≤
      (after key).copied_lamports.val + sumWithdrawn deltas * NATIVE_SOL_UNIT := by
  obtain ⟨_, hsuffix, hfunded, hstart⟩ := fresh_vault_committed_suffix
    history committed insts thread tailFrame created rent
  have h := native_physical_sequence_solvency_from pool key rentMin rest deltas
    t.1.after after 0 finalOut positive hsuffix ledger classes hstart
  simpa only [hfunded, vaultCopy, Nat.zero_add] using h

#print axioms transactions_at_split
#print axioms fresh_vault_excluded_at_first_transaction
#print axioms fresh_vault_excluded_at_campaign_entry
#print axioms fresh_vault_committed_suffix
#print axioms fresh_vault_suffix_solvency

end AspisE2E.PortH.L5.Sat
