import AspisRolloverLoad30
import AspisPoolHashRootLocation2

/-! Round 30. The emitted `select_deposit_page_mode_v1` for the lane at index
255 over the eleven-account slice: the current page (index 2, program-owned,
read only) is the full page of 256 retained roots whose last root is the lane
root, the next sequence 256 is on page 1, and the next page (index 3,
System-owned, empty, writable) selects `FreshRollover
CreateOrAllocateSystemOwned 1 bump, 4, 11`. No root or page byte is evaluated;
the page image is the symbolic image of `PageImage30`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
attribute [local instance] Classical.propDecidable

/-- The 256 retained roots of the current page: 255 copies of the encoding of
the zero digest and the encoding of the lane root at slot 255. -/
def Roots30 (zero root : Digest12) : List (Array U8 32#usize) :=
  List.replicate 255 (digestEncoderBytes zero) ++ [digestEncoderBytes root]

theorem roots_length30 (zero root : Digest12) : (Roots30 zero root).length = 256 := by
  simp only [Roots30,List.length_append,List.length_replicate,List.length_singleton]

def CurrentPage30 (laneBytes : Array U8 32#usize) (zero root : Digest12) : Array U8 8256#usize :=
  PageImage30 laneBytes (Roots30 zero root) (roots_length30 zero root)

theorem roots_last30 (zero root : Digest12) :
    (Roots30 zero root)[255]'(by rw [roots_length30]; omega) = digestEncoderBytes root := by
  have h : (List.replicate 255 (digestEncoderBytes zero)).length ≤ 255 := by
    simp only [List.length_replicate]; omega
  unfold Roots30
  rw [List.getElem_append_right h]
  simp only [List.length_replicate,Nat.sub_self,List.getElem_singleton]

theorem roots_decode30 (zero root : Digest12) (zc : CanonicalWords11 zero) (rc : CanonicalWords11 root) :
    ∀ r ∈ Roots30 zero root, ∃ d : Digest12,
      aspis_statement.atomic_statement.decode_digest_canonical r = .ok (.Ok d) := by
  intro r member
  unfold Roots30 at member
  rw [List.mem_append] at member
  rcases member with member | member
  · rw [(List.mem_replicate.mp member).2]
    exact ⟨zero,decode_encoded2 zero zc⟩
  · rw [List.mem_singleton.mp member]
    exact ⟨root,decode_encoded2 root rc⟩

def PageSeedsAt30 (laneBytes : Array U8 32#usize) (pn : U64) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    Array.to_slice laneBytes,Array.to_slice (core.num.U64.to_le_bytes pn)])

/-- The current-page validator succeeds on the full page. -/
theorem validate_current30
    (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (laneInfo page : solana_account_info.AccountInfo) (lane : Lane12) (laneBytes : Array U8 32#usize)
    (zero : Digest12) (zc : CanonicalWords11 zero) (rc : CanonicalWords11 lane.tree.root)
    (indexEq : lane.tree.next_leaf_index = 255#u64) (bump : U8)
    (owner : page.owner = pool) (signer : page.is_signer = false)
    (writable : page.is_writable = false) (executable : page.executable = false)
    (keyBytes : solana_pubkey.Pubkey.to_bytes laneInfo.key = .ok laneBytes)
    (find : solana_pubkey.Pubkey.find_program_address (PageSeeds13 laneBytes) pool = .ok (page.key,bump))
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (borrow : solana_account_info.AccountInfo.try_borrow_data page = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard =
      .ok (Array.to_slice (CurrentPage30 laneBytes zero lane.tree.root))) :
    pair_forest.validate_lane_current_page pool laneInfo page lane false none =
      .ok (.Ok ⟨laneInfo.key,0#u64,0#u64,256#u16⟩) := by
  obtain ⟨sliceComparisonTotality13,pubkeyEqTotality13,isOkAndTotality13,optionResultTotality13,asRefTotality13⟩ :=
    five_premises_from_fixed14 fixed
  have keyDecode : solana_pubkey.Pubkey.new_from_array laneBytes = .ok laneInfo.key :=
    fixed.2.1.1 _ _ keyBytes
  have asRef := asRefTotality13 laneInfo.key laneBytes keyBytes
  have findOk : history.pool_v1_root_page_address pool laneInfo.key (0#u64) = .ok (page.key,bump) := by
    simpa [history.pool_v1_root_page_address,asRef,PageSeeds13,lift,bind_tc_eq] using find
  have decode := page_header30 sliceComparisonTotality13 optionResultTotality13 pubkeyEqTotality13
    laneInfo.key laneBytes (Roots30 zero lane.tree.root) (roots_length30 zero lane.tree.root)
    (roots_decode30 zero lane.tree.root zc rc) keyDecode
  have retained := page_read30 laneInfo.key laneBytes (Roots30 zero lane.tree.root) (roots_length30 zero lane.tree.root)
    lane.tree.root (by rw [roots_last30]; exact decode_encoded2 _ rc)
  obtain ⟨loc,locOk,pg,sl⟩ := AspisRefine.PoolHash2.root_location_success (255#u64)
  have pgEq : loc.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using pg
  have slEq : loc.slot = 255#u16 := by apply UScalar.eq_of_val_eq; simpa using sl
  have add : U16.wrapping_add (255#u16) (1#u16) = 256#u16 := by rfl
  have eqRow := pubkeyEqTotality13
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold CurrentPage30 at read
  unfold pair_forest.validate_lane_current_page
  simp [indexEq,locOk,pgEq,slEq,add,U16.size,U16.numBits,history.require_program_account,history.require_root_page_address,findOk,borrow,read,
    decode,retained,owner,signer,writable,executable,eqRow,core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default,core.result.Result.Insts.CoreOpsTry.branch,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,word_zip_self13,lift,bind_tc_eq]


/-- Primitive observations of the selection: System id, lane key bytes, the
current page borrow and dereference, the two page-address derivations (page 0,
page 1) and the emptiness of the next page. One instance each of the adopted
rows (SDK constant, SdkTypeModels, S2 borrow, SdkAddressDerivation, S2
metadata). -/
def ObsSelect30 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (laneBytes : Array U8 32#usize) (zero root : Digest12) (bump0 bump : U8)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_pubkey.Pubkey.to_bytes (a 1).key = .ok laneBytes ∧
  solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok guard,release) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard =
    .ok (Array.to_slice (CurrentPage30 laneBytes zero root)) ∧
  solana_pubkey.Pubkey.find_program_address (PageSeeds13 laneBytes) pool = .ok ((a 2).key,bump0) ∧
  solana_pubkey.Pubkey.find_program_address (PageSeedsAt30 laneBytes (1#u64)) pool = .ok ((a 3).key,bump) ∧
  solana_account_info.AccountInfo.data_is_empty (a 3) = .ok true

theorem select_rollover30
    (fixed : Fixed10) (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (lane : Lane12) (sequence : U64) (laneBytes : Array U8 32#usize) (zero : Digest12)
    (bump0 bump : U8) (zc : CanonicalWords11 zero) (rc : CanonicalWords11 lane.tree.root)
    (indexEq : lane.tree.next_leaf_index = 255#u64) (sequenceEq : sequence = 256#u64)
    (poolNotSystem : pool ≠ system)
    (owner2 : (a 2).owner = pool) (signer2 : (a 2).is_signer = false)
    (writable2 : (a 2).is_writable = false) (executable2 : (a 2).executable = false)
    (owner3 : (a 3).owner = system) (signer3 : (a 3).is_signer = false)
    (writable3 : (a 3).is_writable = true) (executable3 : (a 3).executable = false)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (obs : ObsSelect30 pool system a laneBytes zero lane.tree.root bump0 bump guard release) :
    pair_forest.select_deposit_page_mode_v1 pool (Entry30 a) (a 1) (a 2) lane sequence false =
      .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 bump,4#usize,11#usize)) := by
  obtain ⟨systemId,keyBytes,borrow,read,find0,find1,emptyOk⟩ := obs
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
  subst sequenceEq
  unfold pair_forest.select_deposit_page_mode_v1 pair_forest.deposit_expected_accounts_v1
  simp only [Bool.false_eq_true,indexEq,loc0Ok,loc1Ok,p0,p1,ne,ne01,validate,cast256_30,root_capacity,findNext,size,count,entry30_len,
    entry30_next,systemId,eqRow,poolNotSystem,owner3,signer3,writable3,executable3,emptyOk,
    processor.plan_fresh_program_pda,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    core.cmp.impls.PartialEqShared.ne,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,
    ite_true,ite_false]
  have sysNe : ¬ (system = pool) := fun h => poolNotSystem h.symm
  have big : ¬ (11#usize ≤ 3#usize) := by scalar_tac
  simp [sysNe,big,bne_self_eq_false,lift,bind_tc_eq]

#print axioms validate_current30
end AspisRefine.BorrowFix30
end
