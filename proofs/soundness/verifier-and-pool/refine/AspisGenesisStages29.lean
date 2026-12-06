import AspisGenesisAntecedent28
import AspisDepositAdmission17

/-! Round 29. Source stages of the genesis deposit with the program-owned page,
extracted from handler success on the ten-account slice (the converse of the
round 28 forward construction). Selection with count ten can only be
`FreshGenesis`; with the page owner equal to the pool the preparation is
`ProgramOwnedZeroed`; the zeroed preparation returns `(2, none)`; the write
stage then succeeds on exactly that mode. No byte list is evaluated. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix29
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- A successful fresh-page plan on an account owned by the program is the
zeroed preparation. -/
theorem plan_fresh_zeroed29 (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (info : solana_account_info.AccountInfo) (pool expected : solana_pubkey.Pubkey) (exact : Usize)
    (prep : processor.FreshPdaPreparationV1)
    (owner : info.owner = pool)
    (success : processor.plan_fresh_program_pda info pool expected exact = .ok (.Ok prep)) :
    prep = .ProgramOwnedZeroed := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold processor.plan_fresh_program_pda at success
  simp only [eqRow,owner,decide_true,bind_ok] at success
  accepted_steps success
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective success)
    exact he.symm

/-- Selection with count ten is FreshGenesis at start three; the preparation is
the zeroed one when the page is owned by the program. -/
theorem select_ten29 (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (laneInfo pageInfo : solana_account_info.AccountInfo)
    (owner : pageInfo.owner = pool)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (sequence : U64) (is_native : Bool) (mode : pair_forest.PairForestDepositPageModeV1) (start : Usize)
    (success : pair_forest.select_deposit_page_mode_v1 pool accounts laneInfo pageInfo
      lane sequence is_native = .ok (.Ok (mode,start,10#usize))) :
    ∃ bump, mode = .FreshGenesis .ProgramOwnedZeroed bump ∧ start = 3#usize ∧ is_native = false := by
  unfold pair_forest.select_deposit_page_mode_v1 pair_forest.deposit_expected_accounts_v1 at success
  cases is_native
  · simp only [Bool.false_eq_true,ite_false,bind_ok] at success
    accepted_steps success
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective success)
      first
      | solve
        | have impossible := congrArg (fun x => x.2.2.val) he
          norm_num [pair_forest.FOREST_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT,
            pair_forest.FOREST_DEPOSIT_ROLLOVER_ACCOUNT_COUNT,UScalar.ofNatCore_val_eq] at impossible
      | (simp only [Prod.mk.injEq] at he
         obtain ⟨hm,hs,-⟩ := he
         subst hm hs
         have zeroed := plan_fresh_zeroed29 eqRow pageInfo pool _ _ _ owner
           ‹processor.plan_fresh_program_pda pageInfo pool _ _ = .ok (.Ok _)›
         exact ⟨_,by rw [zeroed],rfl,rfl⟩)
  · simp only [ite_true,bind_ok] at success
    accepted_steps success
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective success)
      have impossible := congrArg (fun x => x.2.2.val) he
      norm_num [pair_forest.FOREST_NATIVE_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT,
        pair_forest.FOREST_NATIVE_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT,
        pair_forest.FOREST_NATIVE_DEPOSIT_ROLLOVER_ACCOUNT_COUNT,UScalar.ofNatCore_val_eq] at impossible

theorem plan_count29 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (is_native : Bool)
    (rent : solana_rent.Rent) (plan : pair_forest.DepositTransferPlanV1)
    (success : pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs start count is_native rent = .ok (.Ok plan)) :
    count = 10#usize := by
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
  simp only [Slice.len,Entry28,Slice.from_val,List.length_cons,List.length_nil] at observed
  split at observed
  · accepted_steps observed
  · rename_i noDiff
    apply UScalar.eq_of_val_eq
    simpa using noDiff

theorem plan_spl29 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (rent : solana_rent.Rent)
    (plan : pair_forest.DepositTransferPlanV1)
    (success : pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs 3#usize 10#usize false rent = .ok (.Ok plan)) :
    ∃ p : vault.LegacyDepositTransferPlanV1, plan = .Spl p := by
  unfold pair_forest.plan_deposit_transfer_v1 at success
  simp only [Bool.false_eq_true,ite_false] at success
  accepted_steps success
  all_goals exact ⟨_,(core.result.Result.Ok.inj (Result.ok_injective success)).symm⟩

theorem page_index29 : pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = 2#usize := by
  simp [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]

private theorem prepare_fresh_zeroed_inv29 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (payer page sys : solana_account_info.AccountInfo)
    (laneKey : solana_pubkey.Pubkey) (pageNum : U64) (bump : U8) (is_native : Bool)
    (rent : solana_rent.Rent) (runtime runtime1 : R) (len : Option Usize) (upd : Option U64)
    (h : pair_forest.prepare_fresh_deposit_page_v1 inst pool payer page sys laneKey pageNum bump
      .ProgramOwnedZeroed is_native rent runtime = .ok (.Ok (len,upd),runtime1)) :
    len = none := by
  unfold pair_forest.prepare_fresh_deposit_page_v1 at h
  simp only [preparation_ne28,bind_ok] at h
  accepted_steps h
  all_goals
    simp_all [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The zeroed genesis preparation returns page index two and no created length. -/
theorem prepare_zeroed_inv29 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (laneInfo pageInfo : solana_account_info.AccountInfo) (bump : U8) (is_native : Bool) (token_start : Usize)
    (rent : solana_rent.Rent) (runtime runtime1 : R) (idx : Usize) (len : Option Usize) (upd : Option U64)
    (success : pair_forest.prepare_deposit_writable_page_v1 inst pool accounts laneInfo pageInfo
      (.FreshGenesis .ProgramOwnedZeroed bump) is_native token_start rent runtime = .ok (.Ok (idx,len,upd),runtime1)) :
    idx = 2#usize ∧ len = none := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at success
  cases is_native with
  | true =>
    simp only [ite_true] at success
    obtain ⟨_, _, success⟩ := bind_ok_inv _ _ _ success
    obtain ⟨_, _, success⟩ := bind_ok_inv _ _ _ success
    obtain ⟨_, _, success⟩ := bind_ok_inv _ _ _ success
    obtain ⟨⟨r, rt⟩, hFresh, success⟩ := bind_ok_inv _ _ _ success
    obtain ⟨cf, hCf, success⟩ := bind_ok_inv _ _ _ success
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf
      have := Result.ok_injective hCf; subst this
      obtain ⟨r1, hRes, success⟩ := bind_ok_inv _ _ _ success
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at hRes
      obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
      have := Result.ok_injective hRes; subst this
      cases (Prod.mk.inj (Result.ok_injective success)).1
    | Ok val =>
      rcases val with ⟨cLen, uLam⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf
      have := Result.ok_injective hCf; subst this
      have hEq := Result.ok_injective success
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hEq
      rcases hEq with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨page_index29, prepare_fresh_zeroed_inv29 inst pool _ pageInfo _ laneInfo.key 0#u64 bump true rent runtime rt cLen uLam hFresh⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at success
    obtain ⟨_, _, success⟩ := bind_ok_inv _ _ _ success
    obtain ⟨_, _, success⟩ := bind_ok_inv _ _ _ success
    obtain ⟨⟨r, rt⟩, hFresh, success⟩ := bind_ok_inv _ _ _ success
    obtain ⟨cf, hCf, success⟩ := bind_ok_inv _ _ _ success
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf
      have := Result.ok_injective hCf; subst this
      obtain ⟨r1, hRes, success⟩ := bind_ok_inv _ _ _ success
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at hRes
      obtain ⟨_, _, hRes⟩ := bind_ok_inv _ _ _ hRes
      have := Result.ok_injective hRes; subst this
      cases (Prod.mk.inj (Result.ok_injective success)).1
    | Ok val =>
      rcases val with ⟨cLen, uLam⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf
      have := Result.ok_injective hCf; subst this
      have hEq := Result.ok_injective success
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hEq
      rcases hEq with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨page_index29, prepare_fresh_zeroed_inv29 inst pool _ pageInfo _ laneInfo.key 0#u64 bump false rent runtime rt cLen uLam hFresh⟩

/-- Generic decomposition of the handler success on the ten-account slice. -/
theorem handler_decompose29
    (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool
      (Entry28 a) data rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs is_native mode start count plan idx len upd runtime1,
      pair_forest.load_deposit_inputs_v1 pool (Entry28 a) data = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.select_deposit_page_mode_v1 pool (Entry28 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence is_native = .ok (.Ok (mode,start,count)) ∧
      pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs start count is_native rent = .ok (.Ok plan) ∧
      pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry28 a) (a 1) (a 2) mode is_native start rent runtime =
        .ok (.Ok (idx,len,upd),runtime1) ∧
      pair_forest.write_deposit_accounts_v1 (Entry28 a) idx len mode inputs = .ok (.Ok ()) := by
  have lane : Slice.index_usize (Entry28 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [Entry28,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (Entry28 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
    simp [Entry28,Slice.index_usize,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at success
  simp only [lane,page,bind_ok] at success
  accepted_steps success
  all_goals
    have he := Result.ok_injective success
    cases he
    exact ⟨_,_,_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩

#print axioms plan_fresh_zeroed29
#print axioms select_ten29
#print axioms plan_count29
#print axioms prepare_zeroed_inv29
#print axioms handler_decompose29

end AspisRefine.BorrowFix29
end
