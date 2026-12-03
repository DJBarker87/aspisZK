import AspisGenesisSelect28

/-! Round 28, item (e). The payer and System-program precheck and the
program-owned zeroed preparation of the genesis page: no CPI, so the runtime
value is returned unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix28
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- The payer (index 8) and System program (index 9) of the ten-account table pass
the emitted precheck. -/
theorem payer28 (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (key : (raw 9).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader) :
    processor.require_payer_and_system_program (Accounts28 pool token loader system nativeLoader raw 8)
      (Accounts28 pool token loader system nativeLoader raw 9) = .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [processor.require_payer_and_system_program,Accounts28,systemId,nativeId,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,eqRow,key,lift,bind_tc_eq]

/-- Rent and lamports observations of the page, one instance each of the
S2 lamports metadata and the SDK Rent row. -/
def ObsPrepare28 (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (image : Array U8 8256#usize) (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (lamports : U64) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok guard,release) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice image) ∧
  solana_account_info.AccountInfo.impl.lamports (a 2) = .ok lamports ∧
  solana_rent.Rent.is_exempt rent lamports 8256#usize = .ok true

theorem require_zeroed28 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (image : Array U8 8256#usize)
    (zero : history.page_bytes_are_zero (Array.to_slice image) = .ok true)
    (rent : solana_rent.Rent) (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (lamports : U64)
    (owner : info.owner = pool) (writable : info.is_writable = true) (executable : info.executable = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice image))
    (balance : solana_account_info.AccountInfo.impl.lamports info = .ok lamports)
    (exempt : solana_rent.Rent.is_exempt rent lamports 8256#usize = .ok true) :
    pair_forest.require_program_owned_zeroed info pool 8256#usize rent = .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [pair_forest.require_program_owned_zeroed,history.require_program_account,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,eqRow,owner,writable,executable,
    borrow,read,array_len12,zero,balance,exempt,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

theorem preparation_ne28 :
    processor.FreshPdaPreparationV1.Insts.CoreCmpPartialEqFreshPdaPreparationV1.eq
      .ProgramOwnedZeroed .CreateOrAllocateSystemOwned = .ok false := by
  simp [processor.FreshPdaPreparationV1.Insts.CoreCmpPartialEqFreshPdaPreparationV1.eq,
    processor.FreshPdaPreparationV1.read_discriminant]

theorem prepare_genesis_zeroed28 {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (bump : U8)
    (image : Array U8 8256#usize)
    (zero : history.page_bytes_are_zero (Array.to_slice image) = .ok true)
    (rent : solana_rent.Rent) (runtime : R)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (lamports : U64)
    (key : (raw 9).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (obs : ObsPrepare28 rent (Accounts28 pool token loader system nativeLoader raw) image guard release lamports) :
    let a := Accounts28 pool token loader system nativeLoader raw
    pair_forest.prepare_deposit_writable_page_v1 inst pool (Entry28 a) (a 1) (a 2)
      (.FreshGenesis .ProgramOwnedZeroed bump) false 3#usize rent runtime = .ok (.Ok (2#usize,none,none),runtime) := by
  dsimp only
  obtain ⟨borrow,read,balance,exempt⟩ := obs
  have payer := payer28 fixed pool token loader system nativeLoader raw key systemId nativeId
  have page := require_zeroed28 fixed pool (Accounts28 pool token loader system nativeLoader raw 2) image zero rent guard release lamports
    (by simp [Accounts28]) (by simp [Accounts28]) (by simp [Accounts28]) borrow read balance exempt
  have size := page_size3
  have two : pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = 2#usize := by
    simp [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
  simp [pair_forest.prepare_deposit_writable_page_v1,pair_forest.prepare_fresh_deposit_page_v1,entry28_payer,entry28_system,payer,size,page,two,
    preparation_ne28,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms preparation_ne28
#print axioms payer28
#print axioms require_zeroed28
#print axioms prepare_genesis_zeroed28
end AspisRefine.BorrowFix28
end
