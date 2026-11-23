import AspisAllKindsCalls41
import AspisWithdrawLayer2Plug25
import AspisDepositLayer1Statement17m
import AspisGenesisWitness29
import AspisRolloverOwnedStatement34
import AspisGenesisSysStatement40
import AspisRolloverLink40

/-! Round 41. One composed statement over the six one-instruction Pool transaction kinds.

`Tx41 pool token t rss` is a sum type with one constructor per kind. A constructor carries the
execution data of its kind and EXACTLY the hypotheses of that kind's final Layer 1 + Layer 2
plug, and nothing else:

  existingSamePage     deposit_layer2_plug17m  with deposit_layer1_17m
  genesisProgramOwned  deposit_layer2_plug29
  rolloverProgramOwned deposit_layer2_plug34
  genesisSystemCreated deposit_layer2_plug40_genesis   (adopted rows bundle, row S)
  rolloverSystemCreated deposit_layer2_plug40_rollover (adopted rows bundle, row S)
  withdrawal           withdraw_layer2_with_debit25    (row E)

`layer2_all_kinds41` proves, by cases from those plugs, `PhysicalTransaction` and the solvency
inequality `SolvencyConclusion4` (the conclusion of `layer2_proved7`) for the transaction's vault
key. No new mathematics; the only new fact is `poolCalls_eq41`, which identifies the two
Pool-call counters used by the plugs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix41
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
attribute [local instance] Classical.propDecidable

/-- The adopted rows that the two System-created kinds take as separate premises (the other
adopted rows of every kind are conjuncts of that kind's antecedent; the record lists them). -/
structure AdoptedRows41 : Prop where
  poolSystemTokenDistinct : AspisContracts.SdkConstant.poolSystemTokenDistinct
  systemMetas33 : AspisContracts.SdkInstructionBuilders.systemMetas33

/-- The transaction-level facts of a single-root transaction with one Pool invocation, the same
for every kind (premises of the plugs after the Layer 1 antecedent). -/
structure TxFacts41 (pool token system : solana_pubkey.Pubkey) (root : Execution21)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  systemDifferent : system ≠ token
  preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1
  committed : t.1.committed = true
  rootEnumeration : t.1.instructions = t.2.map Prod.fst
  soleRoot : t.2.map Prod.fst = [root]
  threading : Thread21 t.1.instructions t.1.entry t.1.tentative
  receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1)
  onlyPool : AspisRefine.BorrowFix11.PoolCalls11 pool root = 1

/-- The six one-instruction transaction kinds, each with the premises of its plug. -/
inductive Tx41 (pool token : solana_pubkey.Pubkey) (t : ObservedTransaction13)
    (rss : List (List Receipt1)) : Type where
  | existingSamePage
      (a : Fin 8 → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (antecedent : AspisRefine.BorrowFix16.Antecedent16 pool token a data rent runtime runtimeOut cells
        lamports root entryIx depth top n)
      (frame : AspisRefine.BorrowFix18m.TokenFrame17m root)
      (facts : TxFacts41 pool token system root t rss) : Tx41 pool token t rss
  | genesisProgramOwned
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (antecedent : AspisRefine.BorrowFix29.Antecedent29 pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (facts : TxFacts41 pool token system root t rss) : Tx41 pool token t rss
  | rolloverProgramOwned
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (antecedent : AspisRefine.BorrowFix34.Antecedent34 pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (facts : TxFacts41 pool token system root t rss) : Tx41 pool token t rss
  | genesisSystemCreated
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (rows : AdoptedRows41)
      (antecedent : AspisRefine.BorrowFix40G.Antecedent40 pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (rowS : AspisRefine.BorrowFix26.SystemBodies26 system root)
      (facts : TxFacts41 pool token system root t rss) : Tx41 pool token t rss
  | rolloverSystemCreated
      (system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
      (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
      (rows : AdoptedRows41)
      (antecedent : AspisRefine.BorrowFix40R.Antecedent40 pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top)
      (frame : AspisRefine.BorrowFix26.CpiFrames26 root)
      (rowS : AspisRefine.BorrowFix26.SystemBodies26 system root)
      (facts : TxFacts41 pool token system root t rss) : Tx41 pool token t rss
  | withdrawal
      (a : Fin 17 → solana_account_info.AccountInfo)
      (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
      (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (rowE : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
      (antecedent : AspisRefine.BorrowFix18.WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut
        cells lamports root entryIx depth top n)
      (facts : TxFacts41 pool token system root t rss) : Tx41 pool token t rss

/-- The vault token account whose solvency inequality the kind concludes. -/
def Tx41.vault {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : Tx41 pool token t rss → solana_pubkey.Pubkey
  | .existingSamePage a .. => (a 6).key
  | .genesisProgramOwned _ a .. => (a 6).key
  | .rolloverProgramOwned _ a .. => (a 7).key
  | .genesisSystemCreated _ a .. => (a 6).key
  | .rolloverSystemCreated _ a .. => (a 7).key
  | .withdrawal a .. => (a 12).key

/-- For every one-instruction transaction of any of the six kinds, the transaction is physical and
the Layer 2 solvency inequality holds for its vault between the state before and after it. -/
theorem layer2_all_kinds41 {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} (x : Tx41 pool token t rss) :
    PhysicalTransaction pool token x.vault t rss ∧
    SolvencyConclusion4 pool token x.vault [rss] t.1.before t.1.after := by
  cases x with
  | existingSamePage a data rent runtime runtimeOut cells lamports root entryIx depth top n system
      antecedent frame f =>
    exact AspisRefine.BorrowFix18.deposit_layer2_plug17m AspisRefine.BorrowFix18m.deposit_layer1_17m
      pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n antecedent frame
      system t rss f.systemDifferent f.preprocess f.committed f.rootEnumeration f.soleRoot f.threading
      f.receiptAssembly f.onlyPool
  | genesisProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      antecedent frame f =>
    exact AspisRefine.BorrowFix29.deposit_layer2_plug29 pool token system a data rent runtime runtimeOut cells
      lamports root entryIx depth top antecedent frame t rss f.systemDifferent f.preprocess f.committed
      f.rootEnumeration f.soleRoot f.threading f.receiptAssembly
      (by rw [poolCalls_eq41]; exact f.onlyPool)
  | rolloverProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      antecedent frame f =>
    exact AspisRefine.BorrowFix34.deposit_layer2_plug34 pool token system a data rent runtime runtimeOut cells
      lamports root entryIx depth top antecedent frame t rss f.systemDifferent f.preprocess f.committed
      f.rootEnumeration f.soleRoot f.threading f.receiptAssembly
      (by rw [poolCalls_eq41]; exact f.onlyPool)
  | genesisSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      antecedent frame rowS f =>
    exact AspisRefine.BorrowFix40G.deposit_layer2_plug40_genesis pool token system a data rent runtime
      runtimeOut cells lamports root entryIx depth top rows.poolSystemTokenDistinct rows.systemMetas33
      antecedent frame rowS t rss f.systemDifferent f.preprocess f.committed f.rootEnumeration f.soleRoot
      f.threading f.receiptAssembly (by rw [poolCalls_eq41]; exact f.onlyPool)
  | rolloverSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      antecedent frame rowS f =>
    exact AspisRefine.BorrowFix40R.deposit_layer2_plug40_rollover pool token system a data rent runtime
      runtimeOut cells lamports root entryIx depth top rows.poolSystemTokenDistinct rows.systemMetas33
      antecedent frame rowS t rss f.systemDifferent f.preprocess f.committed f.rootEnumeration f.soleRoot
      f.threading f.receiptAssembly (by rw [poolCalls_eq41]; exact f.onlyPool)
  | withdrawal a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
      antecedent f =>
    obtain ⟨physical, solvency, -⟩ := AspisRefine.BorrowFix25.withdraw_layer2_with_debit25 rowE pool token a data
      slot rent runtime runtimeOut cells lamports root entryIx depth top n antecedent system t rss
      f.systemDifferent f.preprocess f.committed f.rootEnumeration f.soleRoot f.threading f.receiptAssembly
      f.onlyPool
    exact ⟨physical, solvency⟩

#print axioms layer2_all_kinds41
end AspisRefine.BorrowFix41
end
