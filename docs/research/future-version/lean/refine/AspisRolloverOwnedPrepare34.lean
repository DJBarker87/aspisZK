import AspisRolloverOwnedSelect34
import AspisGenesisPrepare28
import AspisRolloverPrepare30

/-! Round 34. The preparation of the program-owned next page in the rollover: the payer
and System-program precheck on indices 9 and 10, then `require_program_owned_zeroed`
on the next page (index 3). No System call, no runtime call: the runtime is returned
unchanged and the result is `(3, none)`. The observations are the borrow and
dereference of the next page, its balance and the Rent exemption check. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The payer (index 9) and System program (index 10) pass the emitted precheck. -/
theorem payer34 (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (key : (raw 10).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader) :
    processor.require_payer_and_system_program (Accounts34 pool token loader system nativeLoader raw 9)
      (Accounts34 pool token loader system nativeLoader raw 10) = .ok (.Ok ()) := by
  rw [accounts34_ne3 _ _ _ _ _ _ 9 (by decide),accounts34_ne3 _ _ _ _ _ _ 10 (by decide)]
  exact payer30 fixed pool token loader system nativeLoader raw key systemId nativeId

/-- Observations of the zeroed preparation: the borrow of the next page and its
dereference (the all-zero image), its balance, and the Rent exemption check. -/
def ObsPrepare34 (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (guard3 : core.cell.Ref (Slice U8))
    (release3 : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (lamports : U64) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 3) = .ok (.Ok guard3,release3) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard3 = .ok (Array.to_slice (zeroBytes3 8256#usize)) ∧
  solana_account_info.AccountInfo.impl.lamports (a 3) = .ok lamports ∧
  solana_rent.Rent.is_exempt rent lamports 8256#usize = .ok true

theorem prepare_rollover34 {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (bump : U8)
    (rent : solana_rent.Rent) (runtime : R)
    (guard3 : core.cell.Ref (Slice U8))
    (release3 : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (lamports : U64)
    (key10 : (raw 10).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (obs : ObsPrepare34 rent (Accounts34 pool token loader system nativeLoader raw) guard3 release3 lamports) :
    let a := Accounts34 pool token loader system nativeLoader raw
    pair_forest.prepare_deposit_writable_page_v1 inst pool (Entry30 a) (a 1) (a 2)
      (.FreshRollover .ProgramOwnedZeroed 1#u64 bump) rent runtime = .ok (.Ok (3#usize,none),runtime) := by
  dsimp only
  obtain ⟨borrow,read,balance,exempt⟩ := obs
  have payer := payer34 fixed pool token loader system nativeLoader raw key10 systemId nativeId
  have page := require_zeroed28 fixed pool (Accounts34 pool token loader system nativeLoader raw 3)
    (zeroBytes3 8256#usize) (page_zero3 8256#usize) rent guard3 release3 lamports
    (by simp [Accounts34]) (by simp [Accounts34]) (by simp [Accounts34]) borrow read balance exempt
  have size := page_size3
  unfold pair_forest.prepare_deposit_writable_page_v1
  simp only [entry30_next,entry30_payer,entry30_system,payer,preparation_ne28,size,page,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_ok,ite_true,if_true,ite_false,if_false,Bool.false_eq_true]

#print axioms payer34
#print axioms prepare_rollover34
end AspisRefine.BorrowFix34
end
