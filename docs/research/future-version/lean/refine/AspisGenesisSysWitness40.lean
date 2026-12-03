import AspisGenesisSysConsistency40
import AspisGenesisSysWitness38

/-! Round 40. The complete list of primitive observations `Obs40` of the genesis handler with a
System-created page, grouped by source stage, for any System-leg branch: it is `Obs38` with the
observations of the System leg (`obsCreate`) a parameter. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40G
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix38 AspisRefine.BorrowFix40
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The complete list of primitive observations of the genesis handler with a System-created
page, grouped by source stage. -/
def Obs40 (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes laneBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (pageBump vaultBump authorityBump : U8)
    (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (g : Fin 10 → Guard14) (r : Fin 10 → Release14)
    (back : Fin 10 → solana_account_info.AccountInfo → Unit)
    (lam : U64) (obsCreate : Prop) : Prop :=
  ObsLoad28 pool a inputs.master inputs.lane masterImage laneImage (g 0) (g 1) (r 0) (r 1) ∧
  ObsSelect38 pool system a laneBytes pageBump ∧
  ObsPlan14 pool token loader vaultAuthority V poolBytes mint tokenBytes sourceAuthorityBytes
    vaultAuthorityBytes vaultBump authorityBump base (fun i => g (TokenIndex28 i)) (fun i => r (TokenIndex28 i)) ∧
  ObsSettle14 token V cells lamports base (Head14 mint sourceAuthorityBytes)
    (Head14 mint vaultAuthorityBytes) (fun i : Fin 8 => back (Fin.castLE (by omega) i)) ∧
  obsCreate ∧
  solana_rent.Rent.is_exempt rent lam 8256#usize = .ok true ∧
  ObsWrite38 a inputs prefixBytes laneImage (g 1) (r 1) ∧
  (∀ j, j < 10 → solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data))) ∧
  (∀ j, j < 10 → solana_account_info.AccountInfo.data_is_empty (a j) = .ok (decide ((cells (a j).data).val = []))) ∧
  (∀ j, j < 10 → solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports)) ∧
  processor.runtime_stack_height_v1 = .ok (1#usize) ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize) ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_sdk_ids.native_loader.id = .ok nativeLoader ∧
  vault.is_native_sol_identity_v1 inputs.master.identity = .ok false

end AspisRefine.BorrowFix40G
end
