import AspisDepositClosedGoals12
import AspisDepositSatisfier10

/-! Focused environment frontier. The positive master helper uses only a
named pure codec goal and individually stated SDK observations. It is not
load success, handler success, or a whole-antecedent witness. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix12
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
attribute [local instance] Classical.propDecidable

/-- The existing handler requires a read-only, nonsigning master account. -/
def MasterInfo12 (info : solana_account_info.AccountInfo) (pool : solana_pubkey.Pubkey) :
    solana_account_info.AccountInfo :=
  { info with owner := pool, is_signer := false, is_writable := false, executable := false }

def MasterSeeds12 (mint : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize
    [pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,Array.to_slice mint,
      Array.to_slice (Array.make 1#usize [bump])])

theorem byte_zip_self12 (xs : List U8) :
    List.allM (fun x : U8 × U8 => (Result.ok (decide (x.1.val = x.2.val)))) (xs.zip xs) = .ok true := by
  have diagonal : ∀ ys : List U8,
      List.allM (fun x : U8 × U8 => (Result.ok (decide (x.1.val = x.2.val))))
        (ys.map (fun x => (x,x))) = .ok true := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih => simp [List.allM,ih]
  simpa [List.zip] using diagonal xs

/-- Positive SDK-to-helper boundary for actual encoded master bytes.
The parser observation is a local pure precursor, not an environment row. -/
theorem terminal_master_from_image12
    (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (bytes : Array U8 384#usize) (fixed : Fixed10)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (MasterInfo12 info pool) = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice bytes))
    (decode : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
      (Array.to_slice bytes) = .ok (.Ok master))
    (keyBytes : solana_pubkey.Pubkey.to_bytes info.key = .ok master.identity.pool)
    (pda : solana_pubkey.Pubkey.create_program_address (MasterSeeds12 master.identity.asset_mint master.bump)
      pool = .ok (.Ok info.key)) :
    pair_forest.decode_terminal_master_box_v1 pool (MasterInfo12 info pool) = .ok (.Ok master) := by
  have eqRow := fixed.1
  have combinator := fixed.2.2.2.2.2.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  simp only [MasterInfo12] at borrow
  simp only [MasterSeeds12] at pda
  simp [pair_forest.decode_terminal_master_box_v1,pair_forest.decode_master_account,
    history.require_program_account,MasterInfo12,core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default,eqRow,borrow,read,decode,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    pair_forest.master_address_matches,registry.stored_bump_address_matches,
    MasterSeeds12,pda,combinator,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
    core.convert.IntoFrom.into,keyBytes,lift,bind_tc_eq,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,byte_zip_self12]

/-- The bytes are obtained from the named pure goal's existential. SDK
successes are conditional observations at these exact bytes and seed terms;
this theorem does not assert that those observations have occurred. -/
theorem master_image_boundary12 (codec : MasterCodecGoal12) (fixed : Fixed10)
    (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (poolBytes mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8)
    (nonzero : ∀ bytes ∈ [poolBytes,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8)) (assetRange : asset.val < 2147483647) :
    ∃ bytes : Array U8 384#usize,
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
        (MasterValue12 poolBytes mint token deployment registry authority binding asset bump) = .ok (.Ok bytes) ∧
      ∀ (guard : core.cell.Ref (Slice U8))
        (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
      solana_account_info.AccountInfo.try_borrow_data (MasterInfo12 info pool) = .ok (.Ok guard,release) →
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice bytes) →
      solana_pubkey.Pubkey.to_bytes info.key = .ok poolBytes →
      solana_pubkey.Pubkey.create_program_address (MasterSeeds12 mint bump) pool = .ok (.Ok info.key) →
      pair_forest.decode_terminal_master_box_v1 pool (MasterInfo12 info pool) =
        .ok (.Ok (MasterValue12 poolBytes mint token deployment registry authority binding asset bump)) := by
  obtain ⟨bytes,encode,decode⟩ := codec fixed.2.2.2.2.1 poolBytes mint token deployment registry authority binding
    asset bump nonzero assetRange
  refine ⟨bytes,encode,?_⟩
  intro guard release borrow read keyBytes pda
  exact terminal_master_from_image12 pool info _ bytes fixed guard release borrow read decode keyBytes pda

/-- Necessary master SDK observations, extracted from a successful load.
No arithmetic goal can replace this environment boundary. -/
theorem load_requires_master_read12
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1)
    (success : pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) OneData10 = .ok (.Ok inputs)) :
    ∃ (guard : core.cell.Ref (Slice U8))
      (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
      (bytes : Slice U8),
      solana_account_info.AccountInfo.try_borrow_data (a 0) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes := by
  have at0 : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok (a 0) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX]
  have at1 : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have master : ∃ value, pair_forest.decode_terminal_master_box_v1 pool (a 0) = .ok (.Ok value) := by
    unfold pair_forest.load_deposit_inputs_v1 at success
    simp only [at0,at1,bind_ok] at success
    accepted_steps success
    all_goals exact ⟨_,by assumption⟩
  obtain ⟨value,observed⟩ := master
  have inner : ∃ m, pair_forest.decode_master_account pool (a 0) false = .ok (.Ok m) := by
    unfold pair_forest.decode_terminal_master_box_v1 at observed
    accepted_steps observed
    all_goals exact ⟨_,by assumption⟩
  obtain ⟨m,observed⟩ := inner
  unfold pair_forest.decode_master_account at observed
  accepted_steps observed
  all_goals exact ⟨_,_,_,by assumption,by assumption⟩

/-- Repeated successful calls on the same handle cannot deliver two byte
slices. This is functional determinism, without a physical-state equation. -/
theorem repeated_read_equal12
    (info : solana_account_info.AccountInfo)
    (g h : core.cell.Ref (Slice U8))
    (r s : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (before after : Slice U8)
    (firstBorrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok g,r))
    (secondBorrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok h,s))
    (firstRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok before)
    (secondRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref h = .ok after) : before = after := by
  have guards := core.result.Result.Ok.inj (congrArg Prod.fst
    (Result.ok_injective (firstBorrow.symm.trans secondBorrow)))
  subst h
  exact Result.ok_injective (firstRead.symm.trans secondRead)

#print axioms byte_zip_self12
#print axioms terminal_master_from_image12
#print axioms master_image_boundary12
#print axioms load_requires_master_read12
#print axioms repeated_read_equal12
end AspisRefine.BorrowFix12
end
