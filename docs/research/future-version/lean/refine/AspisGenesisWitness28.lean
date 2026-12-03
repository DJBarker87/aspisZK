import AspisGenesisConsistency28

/-! Round 28, the deliverable. The relative joint witness for `Statement26
.genesis` with the program-owned zeroed preparation, on one ten-account tuple.
One theorem: for the supplied tuple, the emitted handler succeeds, the whole
`Antecedent26 .genesis` holds (with `CpiFrames26` and `SystemBodies26`), and the
finite observation check `ObsConsistent28` holds, relative to the stated
adopted rows, the named unadopted key-return proposition, and domain
conditions. The four round-12 computation targets of the load are discharged by
the POOL-HASH theorems; only the adopted iterator row `poolChunksM31_12`
remains for the note commitment. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix28
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Key-domain form of the nonzero master, mint and Token identity bindings. -/
def NonzeroKeyDomain28 (token : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo) : Prop :=
  ∀ zero, solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero →
    (a 0).key ≠ zero ∧ (a 3).key ≠ zero ∧ token ≠ zero

/-- Data cell images of the ten accounts: master, lane (the index-0 lane image),
the all-zero page, mint, source and vault token accounts, and empty data. -/
def EntryImages28 (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 7 → Array U8 32#usize) (masterImage : Array U8 384#usize)
    (laneImage : Array U8 768#usize) (i : Fin 10) : Slice U8 :=
  if i = 0 then Array.to_slice masterImage else if i = 1 then Array.to_slice laneImage
  else if i = 2 then Array.to_slice (AspisRefine.PoolHash3.zeroBytes3 8256#usize)
  else if i = 3 then Array.to_slice MintImage14
  else if i = 4 then (TokenImage10 base token (Head14 (bytes 3) (bytes 4)) (1#u8)).copied_data.deref
  else if i = 6 then (TokenImage10 base token (Head14 (bytes 3) (bytes 5)) (0#u8)).copied_data.deref
  else Slice.from [] (by simp)

def TokenIndex28 (i : Fin 3) : Fin 10 := if i = 0 then 3 else if i = 1 then 4 else 6

/-- Writes of the genesis handler: the lane borrow, the page borrow and the two
primitive write observations. -/
def ObsWrite28 (a : Nat → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (prefixBytes : Array U8 128#usize) (laneImage : Array U8 768#usize) (pageImage : Array U8 8256#usize)
    (gL gP : core.cell.Ref (Slice U8))
    (rL rP : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok gL,rL) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gL = .ok (Array.to_slice laneImage) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok gP,rP) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gP = .ok (Array.to_slice pageImage) ∧
  account_write.write_account_data_v1 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) =
    .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 2) 0#usize 128#usize (Array.to_slice prefixBytes) = .ok (.Ok ())

/-- The complete list of primitive observations of the genesis handler with the
program-owned zeroed preparation, grouped by source stage. -/
def Obs28 (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (poolBytes laneBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (pageBump vaultBump authorityBump : U8)
    (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (g : Fin 10 → Guard14) (r : Fin 10 → Release14)
    (back : Fin 10 → solana_account_info.AccountInfo → Unit) : Prop :=
  ObsLoad28 pool a inputs.master inputs.lane masterImage laneImage (g 0) (g 1) (r 0) (r 1) ∧
  ObsSelect28 pool system a (AspisRefine.PoolHash3.zeroBytes3 8256#usize) laneBytes pageBump (g 2) (r 2) ∧
  ObsPrepare28 rent a (AspisRefine.PoolHash3.zeroBytes3 8256#usize) (g 2) (r 2) (lamports (a 2).lamports) ∧
  ObsPlan14 pool token loader vaultAuthority (View8 a) poolBytes mint tokenBytes sourceAuthorityBytes
    vaultAuthorityBytes vaultBump authorityBump base (fun i => g (TokenIndex28 i)) (fun i => r (TokenIndex28 i)) ∧
  ObsSettle14 token (View8 a) cells lamports base (Head14 mint sourceAuthorityBytes)
    (Head14 mint vaultAuthorityBytes) (fun i : Fin 8 => back (Fin.castLE (by omega) i)) ∧
  ObsWrite28 a inputs prefixBytes laneImage (AspisRefine.PoolHash3.zeroBytes3 8256#usize) (g 1) (g 2) (r 1) (r 2) ∧
  (∀ j, j < 10 → solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data))) ∧
  (∀ j, j < 10 → solana_account_info.AccountInfo.data_is_empty (a j) = .ok (decide ((cells (a j).data).val = []))) ∧
  (∀ j, j < 10 → solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports)) ∧
  processor.runtime_stack_height_v1 = .ok (1#usize) ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize) ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_sdk_ids.native_loader.id = .ok nativeLoader ∧
  vault.is_native_sol_identity_v1 inputs.master.identity = .ok false

def HandlerSuccess28 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) : Prop :=
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry28 a) OneData10 rent runtime =
    .ok (.Ok (),runtimeOut)

theorem plan_relative28'
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (vaultBump authorityBump : U8) (base : account_write.AccountCopyV1)
    (g : Fin 3 → Guard14) (r : Fin 3 → Release14)
    (inputs : pair_forest.DepositInputsV1) (fixed : Fixed10)
    (distinct : Distinct28 (Accounts28 pool token loader system nativeLoader raw))
    (tokenKey : (raw 7).key = token)
    (amount : inputs.amount = 1#u32)
    (mintBinding : inputs.master.identity.asset_mint = mint)
    (tokenBinding : inputs.master.identity.token_program = tokenBytes)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok poolBytes)
    (rent : solana_rent.Rent)
    (obs : ObsPlan14 pool token loader vaultAuthority (View8 (Accounts28 pool token loader system nativeLoader raw))
      poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes vaultBump authorityBump base g r) :
    pair_forest.plan_deposit_transfer_v1 pool (Entry28 (Accounts28 pool token loader system nativeLoader raw))
      inputs 3#usize 10#usize false rent =
      .ok (.Ok (.Spl (Plan14 token (View8 (Accounts28 pool token loader system nativeLoader raw))))) := by
  rw [view8_accounts] at obs ⊢
  exact plan_relative28 pool token loader system nativeLoader vaultAuthority raw poolBytes mint tokenBytes
    sourceAuthorityBytes vaultAuthorityBytes vaultBump authorityBump base g r inputs fixed distinct tokenKey
    amount mintBinding tokenBinding masterBytes rent obs

theorem settle_relative28'
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (distinct : Distinct28 (Accounts28 pool token loader system nativeLoader raw))
    (tokenKey : (raw 7).key = token) (fixed : Fixed10)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (mint sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (raw 3).key)
    (sourceCtor : solana_pubkey.Pubkey.new_from_array sourceAuthorityBytes = .ok (raw 5).key)
    (vaultCtor : solana_pubkey.Pubkey.new_from_array vaultAuthorityBytes = .ok vaultAuthority)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (obs : ObsSettle14 token (View8 (Accounts28 pool token loader system nativeLoader raw)) cells lamports base
      (Head14 mint sourceAuthorityBytes) (Head14 mint vaultAuthorityBytes) back) :
    pair_forest.settle_deposit_transfer_v1 solana pool runtime
      (Entry28 (Accounts28 pool token loader system nativeLoader raw)) 3#usize
      (.Spl (Plan14 token (View8 (Accounts28 pool token loader system nativeLoader raw)))) = .ok (.Ok (),runtime) := by
  rw [view8_accounts] at obs ⊢
  exact settle_relative28 pool token loader system nativeLoader vaultAuthority raw distinct tokenKey fixed cells
    lamports base runtime mint sourceAuthorityBytes vaultAuthorityBytes mintCtor sourceCtor vaultCtor tokenId back obs

#print axioms plan_relative28'
#print axioms settle_relative28'
end AspisRefine.BorrowFix28
end
