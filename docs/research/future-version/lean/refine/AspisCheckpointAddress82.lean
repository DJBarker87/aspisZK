import AspisCheckpointFresh79
import AspisCheckpointReadWrite59

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix82
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix79 AspisRefine.PoolHash3

theorem checkpoint_address_reuse82
    (fixed : Fixed10) (asRef : AspisContracts.SdkTypeModels.poolAsRef10)
    (program master : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (info : solana_account_info.AccountInfo) (bump : U8)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : solana_pubkey.Pubkey.to_bytes master = .ok mb)
    (find : solana_pubkey.Pubkey.find_program_address
      (Array.to_slice (Array.make 3#usize [pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
        Array.to_slice mb, Array.to_slice (core.num.U64.to_le_bytes 0#u64)])) program = .ok (info.key, bump))
    (owner : info.owner = program) (writable : info.is_writable = true)
    (executable : info.executable = false) (signer : info.is_signer = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice (zeroBytes3 192#usize))) :
    pair_forest.pool_v1_pair_forest_checkpoint_address program master 0#u64 = .ok (info.key,bump) ∧
    processor.plan_fresh_program_pda info program info.key 192#usize = .ok (.Ok processor.FreshPdaPreparationV1.ProgramOwnedZeroed) := by
  constructor
  · simp only [pair_forest.pool_v1_pair_forest_checkpoint_address, asRef master mb bytes, bind_ok, lift, find]
  · exact checkpoint_fresh_reuse79 fixed program info guard release owner writable executable signer borrow read

#print axioms checkpoint_address_reuse82
end AspisRefine.BorrowFix82
end
