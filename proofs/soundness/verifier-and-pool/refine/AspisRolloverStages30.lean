import AspisRolloverSatisfier30
import AspisGenesisStages29
import AspisDepositAdmission17

/-! Round 30. Source stages of the rollover deposit with the System-owned next
page, extracted from handler success on the eleven-account slice (the converse
of the forward construction). Selection with count eleven can only be
`FreshRollover` at start four; with the next page owned by System (and
`pool ≠ system`) the preparation is `CreateOrAllocateSystemOwned`; its
preparation returns page index three and the created length of the copy, with
the copy accepted by `require_program_owned_zeroed_copy_v1`; the write stage
then succeeds on exactly that mode. No byte list is evaluated. -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- A successful fresh-page plan on a System-owned account, with the program
different from System, is the create-or-allocate preparation. -/
theorem plan_fresh_create30 (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (info : solana_account_info.AccountInfo) (pool system expected : solana_pubkey.Pubkey) (exact : Usize)
    (prep : processor.FreshPdaPreparationV1)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (owner : info.owner = system) (different : pool ≠ system)
    (success : processor.plan_fresh_program_pda info pool expected exact = .ok (.Ok prep)) :
    prep = .CreateOrAllocateSystemOwned := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold processor.plan_fresh_program_pda at success
  have ne : ¬ (system = pool) := fun h => different h.symm
  simp only [eqRow,owner,systemId,ne,decide_true,decide_false,bind_ok] at success
  accepted_steps success
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective success)
    exact he.symm

/-- Selection with count eleven is FreshRollover at start four; the preparation
is the create-or-allocate one when the next page (entry 3) is owned by System. -/
theorem select_eleven30 (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (owner : (a 3).owner = system) (different : pool ≠ system)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (sequence : U64) (is_native : Bool) (mode : pair_forest.PairForestDepositPageModeV1) (start : Usize)
    (success : pair_forest.select_deposit_page_mode_v1 pool (Entry30 a) (a 1) (a 2)
      lane sequence is_native = .ok (.Ok (mode,start,11#usize))) :
    ∃ next bump, mode = .FreshRollover .CreateOrAllocateSystemOwned next bump ∧ start = 4#usize ∧ is_native = false := by
  unfold pair_forest.select_deposit_page_mode_v1 pair_forest.deposit_expected_accounts_v1 at success
  cases is_native
  · simp only [Bool.false_eq_true,ite_false,entry30_next,bind_ok] at success
    accepted_steps success
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective success)
      first
      | solve
        | have impossible := congrArg (fun x => x.2.2.val) he
          norm_num [pair_forest.FOREST_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT,
            pair_forest.FOREST_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT,UScalar.ofNatCore_val_eq] at impossible
      | (simp only [Prod.mk.injEq] at he
         obtain ⟨hm,hs,-⟩ := he
         subst hm hs
         have created := plan_fresh_create30 eqRow (a 3) pool system _ _ _ systemId owner different
           ‹processor.plan_fresh_program_pda (a 3) pool _ _ = .ok (.Ok _)›
         exact ⟨_,_,by rw [created],rfl,rfl⟩)
  · simp only [ite_true,entry30_next,bind_ok] at success
    accepted_steps success
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective success)
      have impossible := congrArg (fun x => x.2.2.val) he
      norm_num [pair_forest.FOREST_NATIVE_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT,
        pair_forest.FOREST_NATIVE_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT,
        pair_forest.FOREST_NATIVE_DEPOSIT_ROLLOVER_ACCOUNT_COUNT,UScalar.ofNatCore_val_eq] at impossible

theorem plan_count30 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (is_native : Bool)
    (rent : solana_rent.Rent) (plan : pair_forest.DepositTransferPlanV1)
    (success : pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs start count is_native rent = .ok (.Ok plan)) :
    count = 11#usize := by
  unfold pair_forest.plan_deposit_transfer_v1 at success
  obtain ⟨r,observed,success⟩ := bind_ok_inv _ _ _ success
  have exactCount : r = .Ok () := by
    cases r with
    | Ok value => cases value; rfl
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at success
  rw [exactCount] at observed
  unfold pair_forest.require_exact_account_count at observed
  simp only [Slice.len,Entry30,Slice.from_val,List.length_cons,List.length_nil] at observed
  split at observed
  · accepted_steps observed
  · rename_i noDiff
    apply UScalar.eq_of_val_eq
    simpa using noDiff

theorem plan_spl30 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (rent : solana_rent.Rent)
    (plan : pair_forest.DepositTransferPlanV1)
    (success : pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs 4#usize 11#usize false rent = .ok (.Ok plan)) :
    ∃ p : vault.LegacyDepositTransferPlanV1, plan = .Spl p := by
  unfold pair_forest.plan_deposit_transfer_v1 at success
  simp only [Bool.false_eq_true,ite_false] at success
  accepted_steps success
  all_goals exact ⟨_,(core.result.Result.Ok.inj (Result.ok_injective success)).symm⟩

/-- The signer seeds built by the preparation, from the lane key's byte slice, the
page number and the bump. -/
def PageSeeds30 (s : Slice U8) (next : U64) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    s,Array.to_slice (core.num.U64.to_le_bytes next),Array.to_slice (Array.make 1#usize [bump])])

/-- The created-page preparation returns page index three and the length of the
returned copy; the copy passed `require_program_owned_zeroed_copy_v1` and came
from `create_or_allocate_pda_copy_v1`. -/
theorem prepare_create_inv30 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (next : U64) (bump : U8) (token_start : Usize) (rent : solana_rent.Rent)
    (runtime runtime1 : processor.SolanaPoolCpiRuntimeV1)
    (idx : Usize) (len : Option Usize) (upd : Option U64)
    (success : pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry30 a) (a 1) (a 2)
      (.FreshRollover .CreateOrAllocateSystemOwned next bump) false token_start rent runtime =
      .ok (.Ok (idx,len,upd),runtime1)) :
    idx = 3#usize ∧ ∃ (copy : account_write.AccountCopyV1) (s : Slice U8),
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok s ∧
      len = some (alloc.vec.Vec.len copy.copied_data) ∧
      processor.create_or_allocate_pda_copy_v1 solana runtime (a 9) (a 3) (a 10) 8256#usize pool
        (PageSeeds30 s next bump) = .ok (.Ok copy,runtime1) ∧
      pair_forest.require_program_owned_zeroed_copy_v1 (a 3) copy pool 8256#usize rent = .ok (.Ok ()) ∧
      processor.require_payer_and_system_program (a 9) (a 10) = .ok (.Ok ()) := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at success
  simp only [Bool.false_eq_true,ite_false,entry30_next,entry30_payer,entry30_system,bind_ok] at success
  obtain ⟨⟨rf, rt⟩, hFresh, success⟩ := bind_ok_inv _ _ _ success
  obtain ⟨cff, hCff, success⟩ := bind_ok_inv _ _ _ success
  cases rf with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCff
    have := Result.ok_injective hCff; subst this
    obtain ⟨rRes, hRes, success⟩ := bind_ok_inv _ _ _ success
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at hRes
    obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
    have := Result.ok_injective hRes; subst this
    cases (Prod.mk.inj (Result.ok_injective success)).1
  | Ok val =>
    rcases val with ⟨cLen, uLam⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCff
    have := Result.ok_injective hCff; subst this
    have hEq := Result.ok_injective success
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hEq
    rcases hEq with ⟨⟨rfl, rfl, rfl⟩, _⟩
    unfold pair_forest.prepare_fresh_deposit_page_v1 at hFresh
    simp only [Bool.false_eq_true,ite_false,preparation_eq30,
      AspisRefine.PoolHash3.page_size3,bind_ok,ite_true] at hFresh
    obtain ⟨r0,h0,hFresh⟩ := bind_ok_inv _ _ _ hFresh
    cases r0 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hFresh
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_ok] at hFresh
      obtain ⟨s,hs,hFresh⟩ := bind_ok_inv _ _ _ hFresh
      obtain ⟨pair,hpair,hFresh⟩ := bind_ok_inv _ _ _ hFresh
      obtain ⟨r1,runtime1',hr1⟩ : ∃ r1 runtime1', pair = (r1,runtime1') := ⟨pair.1,pair.2,rfl⟩
      subst hr1
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hFresh
      | Ok copy =>
        obtain ⟨cf1,hcf1,hFresh⟩ := bind_ok_inv _ _ _ hFresh
        have hcf1' : cf1 = .Continue copy := (Result.ok_injective hcf1).symm
        subst hcf1'
        obtain ⟨r2,hr2,hFresh⟩ := bind_ok_inv _ _ _ hFresh
        cases r2 with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hFresh
        | Ok v =>
          cases v
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hFresh
          have hEq2 := Result.ok_injective hFresh
          simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hEq2
          rcases hEq2 with ⟨⟨rfl, rfl⟩, _⟩
          exact ⟨rfl,copy,s,hs,rfl,hpair,hr2,h0⟩

/-- Generic decomposition of the handler success on the eleven-account slice. -/
theorem handler_decompose30
    (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool
      (Entry30 a) data rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs is_native mode start count plan plan1 idx len upd runtime1,
      pair_forest.load_deposit_inputs_v1 pool (Entry30 a) data = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.select_deposit_page_mode_v1 pool (Entry30 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence is_native = .ok (.Ok (mode,start,count)) ∧
      pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs start count is_native rent = .ok (.Ok plan) ∧
      pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry30 a) (a 1) (a 2) mode is_native start rent runtime =
        .ok (.Ok (idx,len,upd),runtime1) ∧
      pair_forest.settle_deposit_transfer_v1 solana pool runtime1 (Entry30 a) start plan1 = .ok (.Ok (),runtimeOut) ∧
      pair_forest.write_deposit_accounts_v1 (Entry30 a) idx len mode inputs = .ok (.Ok ()) := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at success
  simp only [entry30_lane,entry30_page,bind_ok] at success
  accepted_steps success
  all_goals
    have he := Result.ok_injective success
    cases he
    first
    | exact ⟨_,_,_,_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩
    | (exfalso
       simp_all [core.convert.FromSame,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])

theorem write_rollover_inv30
    (a : Nat → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8)
    (created : Usize)
    (success : pair_forest.write_deposit_accounts_v1 (Entry30 a) 3#usize (some created)
      (.FreshRollover .CreateOrAllocateSystemOwned next bump) inputs = .ok (.Ok ())) :
    ∃ (prefixBytes : Array U8 96#usize) (laneLen : Usize),
      history.new_root_page_prefix_one_v1 (a 1).key next inputs.append.root_sequence inputs.append.root =
        .ok prefixBytes ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (96#usize).val ∧
        (96#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (96#usize).val ≤ created.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 3) 0#usize 96#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) := by
  have lane : Slice.index_usize (Entry30 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [Entry30,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  unfold pair_forest.write_deposit_accounts_v1 pair_forest.deposit_page_write_v1 at success
  simp only [lane,entry30_next,bind_ok,uncurry_apply_pair,lift,AspisRefine.BorrowFix12.lane_size12,
    pair_forest.created_or_account_data_len_v1] at success
  accepted_steps success
  rename_i s5 triple hdep s4 pg hpg s3 laneLen hl s2 hlf s1 hrf s0 u hw
  obtain ⟨prefixBytes,hprefix,htriple⟩ := bind_ok_inv _ _ _ hdep
  have tripleEq := Result.ok_injective htriple
  subst tripleEq
  have pgEq : pg = a 3 := Result.ok_injective (hpg.symm.trans (entry30_next a))
  subst pgEq
  have laneFit := range_fits17 laneLen (0#usize) (768#usize) (Array.to_slice inputs.next_lane_image) hlf
  unfold pair_forest.root_page_write_fits_v1 at hrf
  simp only [lift,bind_ok,AspisRefine.PoolHash27.prefix96_27] at hrf
  have pageFit := range_fits17 created (0#usize) (96#usize) (Array.to_slice prefixBytes) hrf
  unfold pair_forest.write_root_page_v1 at success
  simp only [lift,bind_ok,AspisRefine.PoolHash27.prefix96_27] at success
  exact ⟨prefixBytes,laneLen,hprefix,hl,laneFit,pageFit,hw,success⟩

#print axioms plan_fresh_create30
#print axioms select_eleven30
#print axioms plan_count30
#print axioms prepare_create_inv30
#print axioms handler_decompose30
#print axioms write_rollover_inv30

end AspisRefine.BorrowFix30
end
