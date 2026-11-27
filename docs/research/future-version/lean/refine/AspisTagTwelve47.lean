import AspisKeepKinds45
import AspisTransferPacks46

/-! Round 47, part 1. Every Token instruction of the six Pool kinds is a TransferChecked (first data byte 12).

Emitted builders (pinned Pool emission, AspisX2/Funs.lean of the joint X21 environment, sha256
610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc), all three that construct a Token
`Instruction` outside the vault initialisation path:
* deposit plan `vault.plan_legacy_deposit_transfer_from_identity_v1` (line 19560): the data vector is built by
  `Vec.push data vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT` (line 19855; the constant is `12#u8`, line 19556), the amount
  little-endian bytes and the decimals, and the `Instruction` literal is at line 19902;
* withdrawal plan `vault.withdrawal_plan_from_checked_values_v1` (line 26270): `Vec.push data
  vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT` (line 26300), the `Instruction` literal at line 26321;
* the Token `InitializeAccount3` (first byte 18, `processor.SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT`, line 28110, literal
  line 28174) belongs to the vault-initialisation handler, which is none of the six kinds (a `Tx41`'s only Token receipt is the
  plan instruction, `scopedReceipts16 token [] root = [(plan.instruction,[pool])]` in each Layer 1 conclusion).
The Layer 1 conclusions of all six kinds state `TransferChecked10 token .. = .ok plan.instruction` (the model builder of
AspisDepositLayer1Statement10.lean:50, whose data is `12#u8 :: (amount bytes ++ [decimals])`). This module derives the head
byte from that equation and the Layer 1 receipt list. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix47
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix10 AspisRefine.BorrowFix41 AspisRefine.BorrowFix45
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
attribute [local instance] Classical.propDecidable

theorem head12_of_transferChecked47 (token src mint dst auth : solana_pubkey.Pubkey) (amount : U64) (decimals : U8)
    (ix : solana_instruction.Instruction)
    (built : TransferChecked10 token src mint dst auth amount decimals = .ok ix) :
    ix.data.val.head? = some (12#u8) := by
  unfold TransferChecked10 at built
  simp only [lift,bind_ok] at built
  have same := Result.ok_injective built
  subst ix
  simp [alloc.vec.Vec.val,Slice.from_val]

/-- Every Token receipt of the tree has first data byte 12. -/
def ReceiptsTag12_47 (token : solana_pubkey.Pubkey) (root : Execution21) : Prop :=
  ∀ r ∈ scopedReceipts16 token [] root, r.1.data.val.head? = some (12#u8)

theorem receipts_of_tag12_47 (token pool src mint dst auth : solana_pubkey.Pubkey) (amount : U64)
    (decimals : U8) (ix : solana_instruction.Instruction) (root : Execution21)
    (built : TransferChecked10 token src mint dst auth amount decimals = .ok ix)
    (rec : scopedReceipts16 token [] root = [(ix, [pool])]) : ReceiptsTag12_47 token root := by
  intro r hr
  rw [rec] at hr
  have hr' : r = (ix, [pool]) := List.mem_singleton.mp hr
  subst hr'
  exact head12_of_transferChecked47 token src mint dst auth amount decimals ix built

/-- In each of the six kinds the only Token instruction of the Pool's scope has first byte 12. -/
theorem receipts_tag12_47 {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} (x : Tx41 pool token t rss) : ReceiptsTag12_47 token (kindRoot45 x) := by
  cases x with
  | existingSamePage a data rent runtime runtimeOut cells lamports root entryIx depth top n system
      antecedent frame f =>
    obtain ⟨-, -, inputs, header, plan, append, -, -, -, -, -, -, -, built, rec, -⟩ :=
      AspisRefine.BorrowFix18m.deposit_layer1_17m pool token a data rent runtime runtimeOut cells lamports
        root entryIx depth top n antecedent frame
    exact receipts_of_tag12_47 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec
  | genesisProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      antecedent frame f =>
    obtain ⟨-, -, inputs, prep, bump, plan, prefixBytes, -, -, -, -, -, -, -, built, rec, -⟩ :=
      AspisRefine.BorrowFix29.deposit_layer1_29 pool token system a data rent runtime runtimeOut cells
        lamports root entryIx depth top antecedent frame
    exact receipts_of_tag12_47 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec
  | rolloverProgramOwned system a data rent runtime runtimeOut cells lamports root entryIx depth top
      antecedent frame f =>
    obtain ⟨-, -, inputs, prep, bump, plan, prefixBytes, -, -, -, -, -, -, -, built, rec, -⟩ :=
      AspisRefine.BorrowFix34.deposit_layer1_34 pool token system a data rent runtime runtimeOut cells
        lamports root entryIx depth top antecedent frame
    exact receipts_of_tag12_47 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec
  | genesisSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      antecedent frame rowS f =>
    obtain ⟨-, -, inputs, prep, bump, plan, prefixBytes, -, -, -, -, -, -, -, built, rec, -⟩ :=
      AspisRefine.BorrowFix40G.deposit_layer1_40_genesis pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top rows.poolSystemTokenDistinct rows.systemMetas33 antecedent
        frame rowS
    exact receipts_of_tag12_47 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec
  | rolloverSystemCreated system a data rent runtime runtimeOut cells lamports root entryIx depth top rows
      antecedent frame rowS f =>
    obtain ⟨-, -, inputs, prep, bump, plan, prefixBytes, -, -, -, -, -, -, -, built, rec, -⟩ :=
      AspisRefine.BorrowFix40R.deposit_layer1_40_rollover pool token system a data rent runtime runtimeOut
        cells lamports root entryIx depth top rows.poolSystemTokenDistinct rows.systemMetas33 antecedent
        frame rowS
    exact receipts_of_tag12_47 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec
  | withdrawal a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
      antecedent f =>
    obtain ⟨-, -, inputs, header, marker, plan, verified, dispatch, append, pub, masterBytes, -, -, -, -,
      -, -, -, -, -, built, operation, rec, -⟩ :=
      AspisRefine.BorrowFix25.withdraw_layer1_25 rowE pool token a data slot rent runtime runtimeOut cells
        lamports root entryIx depth top n antecedent
    exact receipts_of_tag12_47 token pool _ _ _ _ plan.amount plan.decimals plan.instruction root built rec

#print axioms head12_of_transferChecked47
#print axioms receipts_tag12_47
end AspisRefine.BorrowFix47
end
