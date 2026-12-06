import AspisRolloverSeparation30

/-! Round 30, the deliverable, definitions. The relative joint witness for
`Statement26 .rollover` on one eleven-account tuple: key-domain condition, the
cell images of the eleven accounts, the complete list of primitive observations
`Obs30` grouped by source stage, and the handler-success proposition. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Key-domain form of the nonzero master, mint and Token identity bindings. -/
def NonzeroKeyDomain30 (token : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo) : Prop :=
  ∀ zero, solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero →
    (a 0).key ≠ zero ∧ (a 4).key ≠ zero ∧ token ≠ zero

/-- Data cell images of the eleven accounts: master, lane (the index-255 lane
image), the full current page, the empty next page, mint, source and vault token
accounts, and empty data. -/
def EntryImages30 (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 7 → Array U8 32#usize) (masterImage : Array U8 384#usize)
    (laneImage : Array U8 768#usize) (pageImage : Array U8 8256#usize) (i : Fin 11) : Slice U8 :=
  if i = 0 then Array.to_slice masterImage else if i = 1 then Array.to_slice laneImage
  else if i = 2 then Array.to_slice pageImage
  else if i = 4 then Array.to_slice MintImage14
  else if i = 5 then (TokenImage10 base token (Head14 (bytes 3) (bytes 4)) (1#u8)).copied_data.deref
  else if i = 7 then (TokenImage10 base token (Head14 (bytes 3) (bytes 5)) (0#u8)).copied_data.deref
  else Slice.from [] (by simp)

def TokenIndex30 (i : Fin 3) : Fin 11 := if i = 0 then 4 else if i = 1 then 5 else 7

def BackMap30 (i : Fin 8) : Fin 11 := ⟨Map8_30 i,by have := i.isLt; simp only [Map8_30]; split <;> omega⟩

/-- Writes of the rollover handler: the lane borrow and the two primitive write
observations. The next page is never borrowed. -/
def ObsWrite30 (a : Nat → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (prefixBytes : Array U8 96#usize) (laneImage : Array U8 768#usize)
    (gL : core.cell.Ref (Slice U8))
    (rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok gL,rL) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gL = .ok (Array.to_slice laneImage) ∧
  account_write.write_account_data_v1 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) =
    .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) 0#usize 96#usize (Array.to_slice prefixBytes) = .ok (.Ok ())

/-- The complete list of primitive observations of the rollover handler, grouped
by source stage. -/
def Obs30 (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (rent rentS : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes laneBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (pageBump0 pageBump vaultBump authorityBump : U8)
    (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (m lam : U64) (ix : solana_instruction.Instruction) : Prop :=
  ObsLoad28 pool a inputs.master inputs.lane masterImage laneImage (g 0) (g 1) (r 0) (r 1) ∧
  ObsSelect30 pool system a laneBytes ZeroDigest11 inputs.lane.tree.root pageBump0 pageBump (g 2) (r 2) ∧
  ObsPlan14 pool token loader vaultAuthority V poolBytes mint tokenBytes sourceAuthorityBytes
    vaultAuthorityBytes vaultBump authorityBump base (fun i => g (TokenIndex30 i)) (fun i => r (TokenIndex30 i)) ∧
  ObsSettle14 token V cells lamports base (Head14 mint sourceAuthorityBytes)
    (Head14 mint vaultAuthorityBytes) (fun i : Fin 8 => back (BackMap30 i)) ∧
  ObsCreate30 pool system a rentS m ix (CreatedPage30 pool lam) (SeedsBump30 laneBytes 1#u64 pageBump)
    (a 9) (a 3) (a 10) (back 9) (back 3) (back 10) ∧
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

def HandlerSuccess30 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) : Prop :=
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry30 a) OneData10 rent runtime =
    .ok (.Ok (),runtimeOut)

end AspisRefine.BorrowFix30
end
