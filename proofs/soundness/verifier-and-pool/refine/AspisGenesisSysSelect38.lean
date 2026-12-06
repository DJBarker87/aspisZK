import AspisGenesisSysPlan38

/-! Round 38. The emitted `select_deposit_page_mode_v1` for a lane at index 0 and a page
that is System-owned and empty: it returns `FreshGenesis CreateOrAllocateSystemOwned bump,
3, 10`. The observations are the System program id, the lane key bytes, the page-address
derivation at page number zero and the emptiness of the page (one instance each of the
adopted SDK rows and the S2 metadata row). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def ObsSelect38 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (laneBytes : Array U8 32#usize) (bump : U8) : Prop :=
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_pubkey.Pubkey.to_bytes (a 1).key = .ok laneBytes ∧
  solana_pubkey.Pubkey.find_program_address (PageSeeds13 laneBytes) pool = .ok ((a 2).key,bump) ∧
  solana_account_info.AccountInfo.data_is_empty (a 2) = .ok true

theorem select_genesis_system38
    (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (lane : Lane12) (sequence : U64) (laneBytes : Array U8 32#usize) (bump : U8)
    (fixed : Fixed10) (indexZero : lane.tree.next_leaf_index = 0#u64)
    (poolNotSystem : pool ≠ system)
    (owner : (a 2).owner = system) (signer : (a 2).is_signer = false)
    (writable : (a 2).is_writable = true) (executable : (a 2).executable = false)
    (obs : ObsSelect38 pool system a laneBytes bump) :
    pair_forest.select_deposit_page_mode_v1 pool (Entry28 a) (a 1) (a 2) lane sequence false =
      .ok (.Ok (.FreshGenesis .CreateOrAllocateSystemOwned bump,3#usize,10#usize)) := by
  obtain ⟨systemId,keyBytes,find,emptyOk⟩ := obs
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
  have sysNe : ¬ (system = pool) := fun h => poolNotSystem h.symm
  simp [pair_forest.select_deposit_page_mode_v1,pair_forest.deposit_expected_accounts_v1,Bool.false_eq_true,ite_false,indexZero,loc0Ok,loc2Ok,systemId,eqRow,poolNotSystem,sysNe,
    core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,owner,emptyOk,size,
    findOk,processor.plan_fresh_program_pda,signer,writable,executable,
    count,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms select_genesis_system38
end AspisRefine.BorrowFix38
end
