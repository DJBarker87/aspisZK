import AspisTxClass43
import AspisVaultPhysicalProof7

/-! Round 43, part 3. The sequence theorem.

`sequence_solvency43`: for every list `ts` of observed transactions, each in `TxClass43` for the
vault `key` (a committed one-instruction Pool transaction of one of the six kinds, a failed
transaction under the corrected failed-transaction row, or a committed transaction with only
foreign calls), threaded from `before` to `after` by `Transactions13`, from an initial vault image of
data length 165, `SolvencyConclusion4` holds for `key` between `before` and `after`. It is
`layer2_proved7` (the proved `Layer2Statement`) applied to the list of `PhysicalTransaction`
facts given by `class_physical43`.

Premises by class: those inside the `kind` constructors (the adopted rows of each Pool kind, row S in
the two System-created kinds, row E in the withdrawal); in `failed` the corrected failed-transaction
row, `preprocess13`, `system ≠ token`, and the vault being Token-owned before the transaction; in
`foreign` the adopted data frame `rawForeignWrite16` at each atom, the error-abort row, wiring and
the same shared facts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix43
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41

theorem sequence_solvency43 (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState)
    (width : initial.copied_data.deref.val.length = 165) (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClass43 pool token key) ts observations) :
    SolvencyConclusion4 pool token key observations before after :=
  AspisRefine.BorrowFix7Proof.layer2_proved7 pool token key initial ts observations before after width start
    thread (classes.imp fun _ _ c => class_physical43 c)

#print axioms sequence_solvency43
end AspisRefine.BorrowFix43
end
