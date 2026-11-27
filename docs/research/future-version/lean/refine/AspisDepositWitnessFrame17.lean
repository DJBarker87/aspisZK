import AspisDepositCpiFrame17
import AspisDepositSatisfier10

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The round-15 physical trace already leaves every unpassed account
unchanged at the CPI. This is independent of all SDK success observations. -/
theorem witness_token_frame17 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) :
    TokenFrame17 (WitnessRoot10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot) := by
  intro reached key unpassed
  have sourceDifferent : key ≠ (a 4).key :=
    Ne.symm (unpassed (a 4) (by simp [SettlementSlice10]))
  have vaultDifferent : key ≠ (a 6).key :=
    Ne.symm (unpassed (a 6) (by simp [SettlementSlice10]))
  change CpiAfter10 token a cells lamports base rest sourceHead vaultHead key =
    EntryWorld10 a cells lamports rest key
  simp only [CpiAfter10,CopiesPost10,if_neg sourceDifferent,if_neg vaultDifferent]

#print axioms witness_token_frame17
end AspisRefine.BorrowFix17
end
