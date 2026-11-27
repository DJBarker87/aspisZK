import AspisTxClass47
import AspisWeakDeposit49
import AspisWeak29_49
import AspisWeak34_49
import AspisWeak40G_49
import AspisWeak40R_49
import AspisWeak24_49

/-! Round 49, part 3. The six kinds without the not-frozen assumption, and the sequence theorem over them.

`Tx49` is `Tx41` (AspisAllKinds41.lean) with each kind's antecedent replaced by its weak form (`Antecedent16w`, `Antecedent29w`,
`Antecedent34w`, `Antecedent40w` for both System-created modes, `WithdrawAntecedent18w`): the conjunct `NonNative3 token V` is
replaced by `NonNativeShape48 token V` and `Live11 V`. `Tx49.toTx41` is the congruence: given row F (`frozenRefuses49`) and the raw
validity of the kind's root (`Raw6`), a weak-antecedent kind gives the old kind (the six `full_of_weak` lemmas). `TxClass49` is
`TxClass47` with the `kind` constructor taking a `Tx49` together with row F and the same trace, rules and `spl` fields;
`toClass47` maps it to `TxClass47` and `sequence_solvency49` is `sequence_solvency47` through that map. The `foreign`, `failed`
and `token` constructors are those of `TxClass47`, unchanged: the `token` class (third-party Token calls) still carries
`AmountDomain6`, which contains the state clause (see `frozen_gap_unrelated49`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix49
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix47
attribute [local instance] Classical.propDecidable

inductive Tx49 (pool token : solana_pubkey.Pubkey) (t : ObservedTransaction13)
    (rss : List (List Receipt1)) : Type where
  | existingSamePage
      (a : Fin 8 → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (antecedent : AspisRefine.BorrowFix49.Antecedent16w pool token a data rent runtime runtimeOut cells
        lamports root entryIx depth top n)
      (frame : AspisRefine.BorrowFix18m.TokenFrame17m root)
      (facts : TxFacts41 pool token system root t rss) : Tx49 pool token t rss
  | genesisProgramOwned
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (antecedent : AspisRefine.BorrowFix29.Antecedent29w pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (facts : TxFacts41 pool token system root t rss) : Tx49 pool token t rss
  | rolloverProgramOwned
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (antecedent : AspisRefine.BorrowFix34.Antecedent34w pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (facts : TxFacts41 pool token system root t rss) : Tx49 pool token t rss
  | genesisSystemCreated
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (rows : AdoptedRows41)
      (antecedent : AspisRefine.BorrowFix40G.Antecedent40w pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (rowS : AspisRefine.BorrowFix26.SystemBodies26 system root)
      (facts : TxFacts41 pool token system root t rss) : Tx49 pool token t rss
  | rolloverSystemCreated
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (rows : AdoptedRows41)
      (antecedent : AspisRefine.BorrowFix40R.Antecedent40w pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (rowS : AspisRefine.BorrowFix26.SystemBodies26 system root)
      (facts : TxFacts41 pool token system root t rss) : Tx49 pool token t rss
  | withdrawal
      (a : Fin 17 → solana_account_info.AccountInfo)
      (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
      (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (rowE : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
      (antecedent : AspisRefine.BorrowFix24.WithdrawAntecedent18w pool token a data slot rent runtime runtimeOut
        cells lamports root entryIx depth top n)
      (facts : TxFacts41 pool token system root t rss) : Tx49 pool token t rss

def Tx49.vault {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : Tx49 pool token t rss → solana_pubkey.Pubkey
  | .existingSamePage a .. => (a 6).key
  | .genesisProgramOwned _ a .. => (a 6).key
  | .rolloverProgramOwned _ a .. => (a 7).key
  | .genesisSystemCreated _ a .. => (a 6).key
  | .rolloverSystemCreated _ a .. => (a 7).key
  | .withdrawal a .. => (a 12).key

def Tx49.root {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : Tx49 pool token t rss → Execution21
  | .existingSamePage _ _ _ _ _ _ _ root .. => root
  | .genesisProgramOwned _ _ _ _ _ _ _ _ root .. => root
  | .rolloverProgramOwned _ _ _ _ _ _ _ _ root .. => root
  | .genesisSystemCreated _ _ _ _ _ _ _ _ root .. => root
  | .rolloverSystemCreated _ _ _ _ _ _ _ _ root .. => root
  | .withdrawal _ _ _ _ _ _ _ _ root .. => root

def Tx49.toTx41 {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} {writes : Writes6} {exec : Exec6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token) :
    (x : Tx49 pool token t rss) → Raw6 writes exec x.root → Tx41 pool token t rss
  | .existingSamePage a data rent runtime runtimeOut cells lamports root entryIx depth top n system
      antecedent frame f, tr =>
    .existingSamePage a data rent runtime runtimeOut cells lamports root entryIx depth top n system
      (full_of_weak16 rowF tr antecedent) frame f
  | .genesisProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      antecedent frame f, tr =>
    .genesisProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      (AspisRefine.BorrowFix29.full_of_weak29 rowF tr antecedent) frame f
  | .rolloverProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      antecedent frame f, tr =>
    .rolloverProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      (AspisRefine.BorrowFix34.full_of_weak34 rowF tr antecedent) frame f
  | .genesisSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      antecedent frame rowS f, tr =>
    .genesisSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      (AspisRefine.BorrowFix40G.full_of_weak40 rows.poolSystemTokenDistinct rows.systemMetas33 rowS rowF tr
        antecedent) frame rowS f
  | .rolloverSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      antecedent frame rowS f, tr =>
    .rolloverSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      (AspisRefine.BorrowFix40R.full_of_weak40 rows.poolSystemTokenDistinct rows.systemMetas33 rowS rowF tr
        antecedent) frame rowS f
  | .withdrawal a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
      antecedent f, tr =>
    .withdrawal a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
      (AspisRefine.BorrowFix24.full_of_weak24 rowF tr antecedent rowE) f

theorem toTx41_vault {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} {writes : Writes6} {exec : Exec6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (x : Tx49 pool token t rss) (tr : Raw6 writes exec x.root) :
    (x.toTx41 rowF tr).vault = x.vault := by
  cases x <;> rfl

theorem toTx41_root {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} {writes : Writes6} {exec : Exec6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (x : Tx49 pool token t rss) (tr : Raw6 writes exec x.root) :
    kindRoot45 (x.toTx41 rowF tr) = x.root := by
  cases x <;> rfl

inductive TxClass49 (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | kind (x : Tx49 pool token t rss) (vault : x.vault = key)
      (writes : Writes6) (exec : Exec6)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (trace : Raw6 writes exec x.root)
      (rules : PoolRules45 token pool x.root)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) :
      TxClass49 pool token key initial t rss
  | failed (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = false) (receipts : rss = [])
      (row : FailedTransactionRow43 system t.1)
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token) : TxClass49 pool token key initial t rss
  | foreign (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (foreignOnly : ∀ r ∈ t.2, ForeignOnly43 pool token r.1)
      (writes : Writes6) (exec : Exec6) (trace : ∀ r ∈ t.2, Raw6 writes exec r.1)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ForeignRules44 token ix.program_id body) :
      TxClass49 pool token key initial t rss
  | token (system pda : solana_pubkey.Pubkey)
      (canonical : Canonical11 pool pda) (initialization : ∃ mint, Initial11 token mint pda initial)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (noPool : ∀ r ∈ t.2, NoPool44 pool r.1)
      (writes : Writes6) (exec : Exec6) (trace : ∀ r ∈ t.2, Raw6 writes exec r.1)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
      (domain : ∀ r ∈ t.2, AmountDomain6 token key r.1)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        RawRules16 pool token pda initial ix.program_id [] r.1) :
      TxClass49 pool token key initial t rss

theorem toClass47 {pool token key : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (c : TxClass49 pool token key initial t rss) : TxClass47 pool token key initial t rss := by
  cases c with
  | kind x vault writes exec rowF trace rules spl =>
    refine TxClass47.kind (x.toTx41 rowF trace) ?_ writes exec ?_ ?_ spl
    · rw [toTx41_vault]; exact vault
    · rw [toTx41_root]; exact trace
    · rw [toTx41_root]; exact rules
  | failed system committed receipts row preprocess systemDifferent =>
    exact TxClass47.failed system committed receipts row preprocess systemDifferent
  | foreign system committed rootEnumeration threading receiptAssembly preprocess systemDifferent aborts roots
      foreignOnly writes exec trace rules =>
    exact TxClass47.foreign system committed rootEnumeration threading receiptAssembly preprocess systemDifferent
      aborts roots foreignOnly writes exec trace rules
  | token system pda canonical initialization committed rootEnumeration threading receiptAssembly preprocess
      systemDifferent aborts roots noPool writes exec trace spl domain rules =>
    exact TxClass47.token system pda canonical initialization committed rootEnumeration threading receiptAssembly
      preprocess systemDifferent aborts roots noPool writes exec trace spl domain rules

theorem sequence_solvency49 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClass49 pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after :=
  sequence_solvency47 pool token key mint pda initial ts observations before after init width start thread
    (classes.imp (fun _ _ c => toClass47 c))

#print axioms Tx49.toTx41
#print axioms toClass47
#print axioms sequence_solvency49
end AspisRefine.BorrowFix49
end
