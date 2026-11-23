import AspisKeepTree45
import AspisAllKinds41

/-! Round 45, part 2. `keep` derived for each of the six Pool kinds.

For a transaction `x : Tx41 pool token t rss` (one of the six kinds) the vault's custody configuration
bytes and live state byte after the transaction are those before it. The derivation uses

* the physical facts of the kind (`layer2_all_kinds41`): `Endpoints4`, `Frames4`, `Nested4` of the root and
  `AllCallsSucceeded` of every instruction;
* the one Token receipt of the root, from the kind's own Layer 1 conclusion (`TransferChecked10 ... = .ok
  plan.instruction`, `scopedReceipts16 token [] root = [(plan.instruction,[pool])]`; for the withdrawal the
  conclusion states the decoded transfer itself): `receipts_transfer45`, so the Pool never issues a
  delegate, authority, close or freeze instruction: its only Token instruction decodes as a transfer;
* the tree lemma `tree45` (AspisKeepTree45.lean), which needs the adopted trace relation `Raw6 writes exec`
  at the root, the owner-change projection `PoolRules45` at the atoms and the candidate projection
  `transferPacks45 exec token` of the adopted round 12 row for the Token call.

The three of those that are hypotheses are listed in the record; they are NOT consequences of the six Layer 1
statements (see AspisKeepTree45.lean for why). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix45
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41
attribute [local instance] Classical.propDecidable

/-- Every Token receipt of the tree decodes as a transfer. -/
def ReceiptsTransfer45 (token : solana_pubkey.Pubkey) (root : Execution21) : Prop :=
  ∀ r ∈ scopedReceipts16 token [] root, ∃ s d n, instructionOp3 r = some (AmountOp3.transfer s d n)

theorem receipts_of_transfer45 (token pool src mint dst auth : solana_pubkey.Pubkey) (amount : U64)
    (decimals : U8) (ix : solana_instruction.Instruction) (root : Execution21)
    (built : AspisRefine.BorrowFix10.TransferChecked10 token src mint dst auth amount decimals = .ok ix)
    (rec : scopedReceipts16 token [] root = [(ix, [pool])]) : ReceiptsTransfer45 token root := by
  intro r hr
  rw [rec] at hr
  have hr' : r = (ix, [pool]) := List.mem_singleton.mp hr
  subst hr'
  obtain ⟨n, decoded⟩ := AspisRefine.BorrowFix16.transfer_class16 token src mint dst auth amount decimals ix
    [pool] built
  exact ⟨src, dst, n, decoded⟩

/-- The Pool root of a kind. -/
def kindRoot45 {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : Tx41 pool token t rss → Execution21
  | .existingSamePage _ _ _ _ _ _ _ root .. => root
  | .genesisProgramOwned _ _ _ _ _ _ _ _ root .. => root
  | .rolloverProgramOwned _ _ _ _ _ _ _ _ root .. => root
  | .genesisSystemCreated _ _ _ _ _ _ _ _ root .. => root
  | .rolloverSystemCreated _ _ _ _ _ _ _ _ root .. => root
  | .withdrawal _ _ _ _ _ _ _ _ root .. => root

/-- The transaction-level facts of the kind, about its root. -/
theorem kindFacts45 {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} (x : Tx41 pool token t rss) :
    ∃ system, TxFacts41 pool token system (kindRoot45 x) t rss := by
  cases x with
  | existingSamePage a data rent runtime runtimeOut cells lamports root entryIx depth top n system
      antecedent frame f => exact ⟨system, f⟩
  | genesisProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      antecedent frame f => exact ⟨system, f⟩
  | rolloverProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      antecedent frame f => exact ⟨system, f⟩
  | genesisSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      antecedent frame rowS f => exact ⟨system, f⟩
  | rolloverSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      antecedent frame rowS f => exact ⟨system, f⟩
  | withdrawal a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
      antecedent f => exact ⟨system, f⟩

/-- In each of the six kinds the only Token instruction of the Pool's scope decodes as a transfer. -/
theorem receipts_transfer45 {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} (x : Tx41 pool token t rss) : ReceiptsTransfer45 token (kindRoot45 x) := by
  cases x with
  | existingSamePage a data rent runtime runtimeOut cells lamports root entryIx depth top n system
      antecedent frame f =>
    obtain ⟨-, -, inputs, header, plan, append, -, -, -, -, -, -, -, built, rec, -⟩ :=
      AspisRefine.BorrowFix18m.deposit_layer1_17m pool token a data rent runtime runtimeOut cells lamports
        root entryIx depth top n antecedent frame
    exact receipts_of_transfer45 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec
  | genesisProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      antecedent frame f =>
    obtain ⟨-, -, inputs, prep, bump, plan, prefixBytes, -, -, -, -, -, -, -, built, rec, -⟩ :=
      AspisRefine.BorrowFix29.deposit_layer1_29 pool token system a data rent runtime runtimeOut cells
        lamports root entryIx depth top antecedent frame
    exact receipts_of_transfer45 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec
  | rolloverProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      antecedent frame f =>
    obtain ⟨-, -, inputs, prep, bump, plan, prefixBytes, -, -, -, -, -, -, -, built, rec, -⟩ :=
      AspisRefine.BorrowFix34.deposit_layer1_34 pool token system a data rent runtime runtimeOut cells
        lamports root entryIx depth top antecedent frame
    exact receipts_of_transfer45 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec
  | genesisSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      antecedent frame rowS f =>
    obtain ⟨-, -, inputs, prep, bump, plan, prefixBytes, -, -, -, -, -, -, -, built, rec, -⟩ :=
      AspisRefine.BorrowFix40G.deposit_layer1_40_genesis pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top rows.poolSystemTokenDistinct rows.systemMetas33 antecedent
        frame rowS
    exact receipts_of_transfer45 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec
  | rolloverSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      antecedent frame rowS f =>
    obtain ⟨-, -, inputs, prep, bump, plan, prefixBytes, -, -, -, -, -, -, -, built, rec, -⟩ :=
      AspisRefine.BorrowFix40R.deposit_layer1_40_rollover pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top rows.poolSystemTokenDistinct rows.systemMetas33 antecedent
        frame rowS
    exact receipts_of_transfer45 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec
  | withdrawal a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
      antecedent f =>
    obtain ⟨-, -, inputs, header, marker, plan, verified, dispatch, append, pub, masterBytes, -, -, -, -,
      -, -, -, -, -, -, operation, rec, -⟩ :=
      AspisRefine.BorrowFix25.withdraw_layer1_25 rowE pool token a data slot rent runtime runtimeOut cells
        lamports root entryIx depth top n antecedent
    intro r hr
    have hr0 : r ∈ scopedReceipts16 token [] root := hr
    rw [rec] at hr0
    have hr' : r = (plan.instruction, [pool]) := List.mem_singleton.mp hr0
    subst hr'
    exact ⟨_, _, _, operation⟩

#print axioms receipts_transfer45
end AspisRefine.BorrowFix45
end
