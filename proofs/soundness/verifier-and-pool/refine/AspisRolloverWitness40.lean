import AspisRolloverConsistency40

/-! Round 40. The complete list of primitive observations Obs40R of the rollover handler with a
System-created next page, grouped by source stage, for any System-leg branch: it is Obs30 with
the observations of the System leg (obsCreate) a parameter. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40R
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix31
open AspisRefine.BorrowFix39 AspisRefine.BorrowFix40
attribute [local instance] Classical.propDecidable

/-- The complete list of primitive observations of the rollover handler, grouped
by source stage. -/
def Obs40R (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes laneBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (pageBump0 pageBump vaultBump authorityBump : U8)
    (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (lam : U64) (obsCreate : Prop) : Prop :=
  ObsLoad28 pool a inputs.master inputs.lane masterImage laneImage (g 0) (g 1) (r 0) (r 1) ∧
  ObsSelect30 pool system a laneBytes ZeroDigest11 inputs.lane.tree.root pageBump0 pageBump (g 2) (r 2) ∧
  ObsPlan14 pool token loader vaultAuthority V poolBytes mint tokenBytes sourceAuthorityBytes
    vaultAuthorityBytes vaultBump authorityBump base (fun i => g (TokenIndex30 i)) (fun i => r (TokenIndex30 i)) ∧
  ObsSettle14 token V cells lamports base (Head14 mint sourceAuthorityBytes)
    (Head14 mint vaultAuthorityBytes) (fun i : Fin 8 => back (BackMap30 i)) ∧
  obsCreate ∧
  solana_rent.Rent.is_exempt rent lam 8256#usize = .ok true ∧
  ObsWrite30 a inputs prefixBytes laneImage (g 1) (r 1) ∧
  (∀ j, j < 11 → solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data))) ∧
  (∀ j, j < 11 → solana_account_info.AccountInfo.data_is_empty (a j) = .ok (decide ((cells (a j).data).val = []))) ∧
  (∀ j, j < 11 → solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports)) ∧
  processor.runtime_stack_height_v1 = .ok (1#usize) ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize) ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_sdk_ids.native_loader.id = .ok nativeLoader ∧
  vault.is_native_sol_identity_v1 inputs.master.identity = .ok false

end AspisRefine.BorrowFix40R
end
