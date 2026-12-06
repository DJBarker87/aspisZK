import AspisGenesisSysConsistency38
import contracts.EntryAccountSeparation_poolAccountsAt28

/-! Round 38, definitions of the joint witness for the genesis deposit with a System-created
page, on one ten-account tuple: the cell images of the ten accounts, the complete list of
primitive observations `Obs38` grouped by source stage, and the handler-success proposition.
The key-domain condition is `NonzeroKeyDomain28` of round 28. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Data cell images of the ten accounts: master, lane (the index-0 lane image), mint, source
and vault token accounts, and empty data (the page, payer and programs). -/
def EntryImages38 (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 7 → Array U8 32#usize) (masterImage : Array U8 384#usize)
    (laneImage : Array U8 768#usize) (i : Fin 10) : Slice U8 :=
  if i = 0 then Array.to_slice masterImage else if i = 1 then Array.to_slice laneImage
  else if i = 3 then Array.to_slice MintImage14
  else if i = 4 then (TokenImage10 base token (Head14 (bytes 3) (bytes 4)) (1#u8)).copied_data.deref
  else if i = 6 then (TokenImage10 base token (Head14 (bytes 3) (bytes 5)) (0#u8)).copied_data.deref
  else Slice.from [] (by simp)

/-- Writes of the genesis handler with a created page: the lane borrow and the two primitive
write observations. The page is never borrowed. -/
def ObsWrite38 (a : Nat → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (prefixBytes : Array U8 128#usize) (laneImage : Array U8 768#usize)
    (gL : core.cell.Ref (Slice U8))
    (rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok gL,rL) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gL = .ok (Array.to_slice laneImage) ∧
  account_write.write_account_data_v1 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) =
    .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 2) 0#usize 128#usize (Array.to_slice prefixBytes) = .ok (.Ok ())

/-- The complete list of primitive observations of the genesis handler with a System-created
page, grouped by source stage. -/
def Obs38 (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (rent rentS : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes laneBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (pageBump vaultBump authorityBump : U8)
    (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (g : Fin 10 → Guard14) (r : Fin 10 → Release14)
    (back : Fin 10 → solana_account_info.AccountInfo → Unit)
    (m lam : U64) (ix : solana_instruction.Instruction) : Prop :=
  ObsLoad28 pool a inputs.master inputs.lane masterImage laneImage (g 0) (g 1) (r 0) (r 1) ∧
  ObsSelect38 pool system a laneBytes pageBump ∧
  ObsPlan14 pool token loader vaultAuthority V poolBytes mint tokenBytes sourceAuthorityBytes
    vaultAuthorityBytes vaultBump authorityBump base (fun i => g (TokenIndex28 i)) (fun i => r (TokenIndex28 i)) ∧
  ObsSettle14 token V cells lamports base (Head14 mint sourceAuthorityBytes)
    (Head14 mint vaultAuthorityBytes) (fun i : Fin 8 => back (Fin.castLE (by omega) i)) ∧
  ObsCreate38 pool system a rentS m ix (CreatedPage30 pool lam) (SeedsBump30 laneBytes 0#u64 pageBump)
    (a 8) (a 2) (a 9) (back 8) (back 2) (back 9) ∧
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

def HandlerSuccess38 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) : Prop :=
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry28 a) OneData10 rent runtime =
    .ok (.Ok (),runtimeOut)

end AspisRefine.BorrowFix38
end
