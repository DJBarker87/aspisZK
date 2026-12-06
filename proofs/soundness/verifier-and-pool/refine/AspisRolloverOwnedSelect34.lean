import AspisRolloverOwnedPlan34
import AspisRolloverSelect30

/-! Round 34. The emitted `select_deposit_page_mode_v1` for the lane at index 255 over
the eleven-account slice when the next page (index 3) is program-owned, writable,
8256 bytes of zero: `FreshRollover ProgramOwnedZeroed 1 bump, 4, 11`. The current page
(index 2) is the full page of round 30. The next page is borrowed once by
`plan_fresh_program_pda`; the observation is that borrow and its dereference. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable

/-- Primitive observations of the selection: lane key bytes, the current page borrow
and dereference, the two page-address derivations (page 0, page 1), and the borrow and
dereference of the next page (all zero). -/
def ObsSelect34 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (laneBytes : Array U8 32#usize) (zero root : Digest12) (bump0 bump : U8)
    (guard guard3 : core.cell.Ref (Slice U8))
    (release release3 : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) :
    Prop :=
  solana_pubkey.Pubkey.to_bytes (a 1).key = .ok laneBytes ∧
  solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok guard,release) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard =
    .ok (Array.to_slice (CurrentPage30 laneBytes zero root)) ∧
  solana_pubkey.Pubkey.find_program_address (PageSeeds13 laneBytes) pool = .ok ((a 2).key,bump0) ∧
  solana_pubkey.Pubkey.find_program_address (PageSeedsAt30 laneBytes (1#u64)) pool = .ok ((a 3).key,bump) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 3) = .ok (.Ok guard3,release3) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard3 = .ok (Array.to_slice (zeroBytes3 8256#usize))

theorem select_rollover34
    (fixed : Fixed10) (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (lane : Lane12) (sequence : U64) (laneBytes : Array U8 32#usize) (zero : Digest12)
    (bump0 bump : U8) (zc : CanonicalWords11 zero) (rc : CanonicalWords11 lane.tree.root)
    (indexEq : lane.tree.next_leaf_index = 255#u64) (sequenceEq : sequence = 256#u64)
    (owner2 : (a 2).owner = pool) (signer2 : (a 2).is_signer = false)
    (writable2 : (a 2).is_writable = false) (executable2 : (a 2).executable = false)
    (owner3 : (a 3).owner = pool) (signer3 : (a 3).is_signer = false)
    (writable3 : (a 3).is_writable = true) (executable3 : (a 3).executable = false)
    (guard guard3 : core.cell.Ref (Slice U8))
    (release release3 : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (obs : ObsSelect34 pool a laneBytes zero lane.tree.root bump0 bump guard guard3 release release3) :
    pair_forest.select_deposit_page_mode_v1 pool (Entry30 a) (a 1) (a 2) lane sequence false =
      .ok (.Ok (.FreshRollover .ProgramOwnedZeroed 1#u64 bump,4#usize,11#usize)) := by
  obtain ⟨keyBytes,borrow,read,find0,find1,borrow3,read3⟩ := obs
  obtain ⟨sliceComparisonTotality13,pubkeyEqTotality13,isOkAndTotality13,optionResultTotality13,asRefTotality13⟩ :=
    five_premises_from_fixed14 fixed
  have asRef := asRefTotality13 (a 1).key laneBytes keyBytes
  have findNext : history.pool_v1_root_page_address pool (a 1).key (1#u64) = .ok ((a 3).key,bump) := by
    simpa [history.pool_v1_root_page_address,asRef,PageSeedsAt30,lift,bind_tc_eq] using find1
  have validate := validate_current30 fixed pool (a 1) (a 2) lane laneBytes zero zc rc indexEq bump0
    owner2 signer2 writable2 executable2 keyBytes find0 guard release borrow read
  obtain ⟨loc0,loc0Ok,pg0,sl0⟩ := AspisRefine.PoolHash2.root_location_success (255#u64)
  obtain ⟨loc1,loc1Ok,pg1,sl1⟩ := AspisRefine.PoolHash2.root_location_success (256#u64)
  have p0 : loc0.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using pg0
  have p1 : loc1.page_number = 1#u64 := by apply UScalar.eq_of_val_eq; simpa using pg1
  have ne : ¬ ((255#u64) = 0#u64) := by decide
  have ne01 : ¬ ((1#u64) = 0#u64) := by decide
  have count : pair_forest.FOREST_DEPOSIT_ROLLOVER_ACCOUNT_COUNT = 11#usize :=
    AspisRefine.BorrowFix26.emitted_rollover_count26
  have eqRow := pubkeyEqTotality13
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have size := page_size3
  have zero3 := page_zero3 8256#usize
  subst sequenceEq
  unfold pair_forest.select_deposit_page_mode_v1 pair_forest.deposit_expected_accounts_v1
  simp only [Bool.false_eq_true,indexEq,loc0Ok,loc1Ok,p0,p1,ne,ne01,validate,cast256_30,root_capacity,findNext,size,count,entry30_len,
    entry30_next,eqRow,owner3,signer3,writable3,executable3,borrow3,read3,zero3,array_len12,
    processor.plan_fresh_program_pda,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    core.cmp.impls.PartialEqShared.ne,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,
    ite_true,ite_false]
  have big : ¬ (11#usize ≤ 3#usize) := by scalar_tac
  simp [-List.reduceReplicate,big,bne_self_eq_false,read3,zero3,array_len12,lift,bind_tc_eq]

#print axioms select_rollover34
end AspisRefine.BorrowFix34
end
