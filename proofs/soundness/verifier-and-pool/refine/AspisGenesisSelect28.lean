import AspisGenesisLoad28
import AspisPoolHashPageDecode3
import AspisPoolHashRootLocation2

/-! Round 28, item (c) and the preparation of item (e). The emitted
`select_deposit_page_mode_v1` for a lane at index 0 and a page that is
program-owned, 8256 bytes, all zero: it returns
`FreshGenesis ProgramOwnedZeroed bump, 3, 10`. The zero scan is the symbolic
`page_zero3` (no byte list evaluated). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix28
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Primitive observations of the selection at the page, one instance each of
adopted rows: data length (S2 metadata), borrow and deref (S2 borrow row), lane
key bytes (SdkTypeModels), page address derivation (SdkAddressDerivation), the
System program id constant. -/
def ObsSelect28 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (image : Array U8 8256#usize) (laneBytes : Array U8 32#usize) (bump : U8)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_account_info.AccountInfo.data_len (a 2) = .ok 8256#usize ∧
  solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok guard,release) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice image) ∧
  solana_pubkey.Pubkey.to_bytes (a 1).key = .ok laneBytes ∧
  solana_pubkey.Pubkey.find_program_address (PageSeeds13 laneBytes) pool = .ok ((a 2).key,bump)

theorem select_genesis_zeroed28
    (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (lane : Lane12) (sequence : U64) (image : Array U8 8256#usize) (laneBytes : Array U8 32#usize) (bump : U8)
    (zero : history.page_bytes_are_zero (Array.to_slice image) = .ok true)
    (fixed : Fixed10) (indexZero : lane.tree.next_leaf_index = 0#u64)
    (poolNotSystem : pool ≠ system)
    (owner : (a 2).owner = pool) (signer : (a 2).is_signer = false)
    (writable : (a 2).is_writable = true) (executable : (a 2).executable = false)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (obs : ObsSelect28 pool system a image laneBytes bump guard release) :
    pair_forest.select_deposit_page_mode_v1 pool (Entry28 a) (a 1) (a 2) lane sequence false =
      .ok (.Ok (.FreshGenesis .ProgramOwnedZeroed bump,3#usize,10#usize)) := by
  obtain ⟨systemId,len,borrow,read,keyBytes,find⟩ := obs
  obtain ⟨neRow,eqRow,_,optionRow,asRefRow⟩ := five_premises_from_fixed14 fixed
  obtain ⟨loc0,loc0Ok,_,_⟩ := AspisRefine.PoolHash2.root_location_success (0#u64)
  obtain ⟨loc2,loc2Ok,_,_⟩ := AspisRefine.PoolHash2.root_location_success sequence
  have asRef := asRefRow (a 1).key laneBytes keyBytes
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have findOk : history.pool_v1_root_page_address pool (a 1).key (0#u64) = .ok ((a 2).key,bump) := by
    simpa [history.pool_v1_root_page_address,asRef,PageSeeds13,lift,bind_tc_eq] using find
  have count : pair_forest.FOREST_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT = 10#usize :=
    AspisRefine.BorrowFix26.emitted_genesis_count26
  have size := page_size3
  simp [pair_forest.select_deposit_page_mode_v1,pair_forest.deposit_expected_accounts_v1,indexZero,loc0Ok,loc2Ok,systemId,eqRow,poolNotSystem,
    pair_forest.account_is_zeroed_program_page,core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,owner,len,size,borrow,read,zero,
    findOk,processor.plan_fresh_program_pda,signer,writable,executable,array_len12,
    count,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms select_genesis_zeroed28
end AspisRefine.BorrowFix28
end
