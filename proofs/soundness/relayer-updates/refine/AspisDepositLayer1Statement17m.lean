import AspisDepositAdmission18
import AspisDepositLayer1Statement16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18m
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Original whole conclusion, with the adopted occurrence frame replacing
the round-16 unproved write-admission premise. -/
def Statement17m : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n →
  TokenFrame17m root →
  LocalPhysical10 pool token (a 6).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
      (plan : vault.LegacyDepositTransferPlanV1) (append : history.RootPageAppendOneV1),
    SourceSites10 pool a data inputs header plan append ∧
    plan.instruction.program_id = token ∧
    plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧
    plan.vault = (a 6).key ∧ plan.authority = (a 5).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
    TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump)

theorem deposit_layer1_17m : Statement17m := by
  intro pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n h frame
  exact deposit_layer1_16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n
    h (write_physical_admission17m h frame)

#print axioms deposit_layer1_17m
end AspisRefine.BorrowFix18m
end
