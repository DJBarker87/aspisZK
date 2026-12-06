import AspisRolloverShape30
import AspisGenesisStages29
import AspisGenesisPrepare28
import AspisGenesisPrefix27

/-! Round 34. Source stages of the rollover deposit with the PROGRAM-OWNED zeroed
next page, extracted from handler success on the eleven-account slice. The
preparation `ProgramOwnedZeroed` of `FreshRollover` is the `else` branch of the
emitted `prepare_deposit_writable_page_v1`: after the payer and System-program
precheck (pure) it calls `require_program_owned_zeroed`, which takes no runtime,
and returns `(3, none)` with the runtime unchanged. No System call occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
open AspisRefine.BorrowFix29 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The next page (entry 3) is owned by the pool at the entry state. -/
def PageProgramOwned34 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  (root.pre (a 3).key).copied_owner = pool

/-- `Antecedent26 .rollover` with the program-owned next-page restriction. No other
conjunct is added; neither candidate row S nor any System-builder fact is used. -/
def Antecedent34
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26 .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  PageProgramOwned34 pool a root

/-- Selection with count eleven is FreshRollover at start four; the preparation is
the zeroed one when the next page (entry 3) is owned by the pool. -/
theorem select_eleven34 (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (owner : (a 3).owner = pool)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (sequence : U64) (is_native : Bool) (mode : pair_forest.PairForestDepositPageModeV1) (start : Usize)
    (success : pair_forest.select_deposit_page_mode_v1 pool (Entry30 a) (a 1) (a 2)
      lane sequence is_native = .ok (.Ok (mode,start,11#usize))) :
    ∃ next bump, mode = .FreshRollover .ProgramOwnedZeroed next bump ∧ start = 4#usize ∧ is_native = false := by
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
         have zeroed := plan_fresh_zeroed29 eqRow (a 3) pool _ _ _ owner
           ‹processor.plan_fresh_program_pda (a 3) pool _ _ = .ok (.Ok _)›
         exact ⟨_,_,by rw [zeroed],rfl,rfl⟩)
  · simp only [ite_true,entry30_next,bind_ok] at success
    accepted_steps success
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective success)
      have impossible := congrArg (fun x => x.2.2.val) he
      norm_num [pair_forest.FOREST_NATIVE_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT,
        pair_forest.FOREST_NATIVE_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT,
        pair_forest.FOREST_NATIVE_DEPOSIT_ROLLOVER_ACCOUNT_COUNT,UScalar.ofNatCore_val_eq] at impossible

private theorem prepare_fresh_zeroed_inv34 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (payer page sys : solana_account_info.AccountInfo)
    (laneKey : solana_pubkey.Pubkey) (pageNum : U64) (bump : U8) (is_native : Bool)
    (rent : solana_rent.Rent) (runtime runtime1 : R) (len : Option Usize) (upd : Option U64)
    (h : pair_forest.prepare_fresh_deposit_page_v1 inst pool payer page sys laneKey pageNum bump
      .ProgramOwnedZeroed is_native rent runtime = .ok (.Ok (len,upd),runtime1)) :
    len = none ∧ runtime1 = runtime := by
  unfold pair_forest.prepare_fresh_deposit_page_v1 at h
  simp only [preparation_ne28,bind_ok] at h
  accepted_steps h
  all_goals
    simp_all [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The zeroed rollover preparation returns page index three and no created length,
and its one check is `require_program_owned_zeroed` on the next page. -/
theorem prepare_zeroed_inv34 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (next : U64) (bump : U8) (is_native : Bool) (token_start : Usize) (rent : solana_rent.Rent)
    (runtime runtime1 : R) (idx : Usize) (len : Option Usize) (upd : Option U64)
    (success : pair_forest.prepare_deposit_writable_page_v1 inst pool (Entry30 a) (a 1) (a 2)
      (.FreshRollover .ProgramOwnedZeroed next bump) is_native token_start rent runtime = .ok (.Ok (idx,len,upd),runtime1)) :
    idx = 3#usize ∧ len = none ∧ runtime1 = runtime := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at success
  cases is_native with
  | true =>
    simp only [ite_true] at success
    obtain ⟨_, _, success⟩ := bind_ok_inv _ _ _ success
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
      have ⟨hL, hR⟩ := prepare_fresh_zeroed_inv34 inst pool _ _ _ (a 1).key next bump true rent runtime rt cLen uLam hFresh
      exact ⟨rfl, hL, hR⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at success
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
      have ⟨hL, hR⟩ := prepare_fresh_zeroed_inv34 inst pool _ _ _ (a 1).key next bump false rent runtime rt cLen uLam hFresh
      exact ⟨rfl, hL, hR⟩

/-- The write stage of the zeroed rollover: lane write and the 96-byte prefix write
on the next page, with fit checks against the page's own data length. -/
theorem write_zeroed_inv34
    (a : Nat → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8)
    (success : pair_forest.write_deposit_accounts_v1 (Entry30 a) 3#usize none
      (.FreshRollover .ProgramOwnedZeroed next bump) inputs = .ok (.Ok ())) :
    ∃ (prefixBytes : Array U8 96#usize) (laneLen pageLen : Usize),
      history.new_root_page_prefix_one_v1 (a 1).key next inputs.append.root_sequence inputs.append.root =
        .ok prefixBytes ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 3) = .ok (.Ok pageLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (96#usize).val ∧
        (96#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (96#usize).val ≤ pageLen.val) ∧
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
  rename_i s6 triple hdep s5 pg hpg s4 laneLen hl s3 pageLen hp s2 hlf s1 hrf s0 u hw
  obtain ⟨prefixBytes,hprefix,htriple⟩ := bind_ok_inv _ _ _ hdep
  have tripleEq := Result.ok_injective htriple
  subst tripleEq
  have pgEq : pg = a 3 := Result.ok_injective (hpg.symm.trans (entry30_next a))
  subst pgEq
  have laneFit := range_fits17 laneLen (0#usize) (768#usize) (Array.to_slice inputs.next_lane_image) hlf
  unfold pair_forest.root_page_write_fits_v1 at hrf
  simp only [lift,bind_ok,AspisRefine.PoolHash27.prefix96_27] at hrf
  have pageFit := range_fits17 pageLen (0#usize) (96#usize) (Array.to_slice prefixBytes) hrf
  unfold pair_forest.write_root_page_v1 at success
  simp only [lift,bind_ok,AspisRefine.PoolHash27.prefix96_27] at success
  exact ⟨prefixBytes,laneLen,pageLen,hprefix,hl,hp,laneFit,pageFit,hw,success⟩

/-- The source stages and write facts of the zeroed rollover, all from the one
handler success. -/
theorem stages34
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 96#usize) (laneLen pageLen : Usize),
      pair_forest.load_deposit_inputs_v1 pool (Entry30 a) data = .ok (.Ok inputs) ∧
      pair_forest.select_deposit_page_mode_v1 pool (Entry30 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshRollover .ProgramOwnedZeroed next bump,4#usize,11#usize)) ∧
      (∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs 4#usize 11#usize false r = .ok (.Ok (.Spl plan))) ∧
      history.new_root_page_prefix_one_v1 (a 1).key next inputs.append.root_sequence inputs.append.root =
        .ok prefixBytes ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 3) = .ok (.Ok pageLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (96#usize).val ∧
        (96#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (96#usize).val ≤ pageLen.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 3) 0#usize 96#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) := by
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have handler' : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry30 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := handler
  have ownerInfo : (a 3).owner = pool := by
    have member := entry_index30 a 3 (by decide)
    have := entryOwner _ _ member
    rw [← this]
    exact pageOwned
  obtain ⟨inputs,is_native,mode,start,count,plan,plan1,idx,len,upd,runtime1,loaded,hnat,selected,planned,prepared,settled,written⟩ :=
    handler_decompose30 pool a data rent runtime runtimeOut handler'
  have countEq := plan_count30 pool a inputs start count is_native rent plan planned
  subst count
  obtain ⟨next,bump,hm,hs,hn⟩ := select_eleven34 fixed.1 pool a ownerInfo inputs.lane
    inputs.append.root_sequence is_native mode start selected
  subst hm hs hn
  obtain ⟨p,rfl⟩ := plan_spl30 pool a inputs rent plan planned
  obtain ⟨hi,hl,-⟩ := prepare_zeroed_inv34 solana pool a next bump false 4#usize rent runtime runtime1 idx len upd prepared
  subst hi hl
  obtain ⟨prefixBytes,laneLen,pageLen,prefixOk,laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite⟩ :=
    write_zeroed_inv34 a inputs next bump written
  exact ⟨inputs,next,bump,p,prefixBytes,laneLen,pageLen,loaded,selected,⟨rent,planned⟩,prefixOk,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite⟩

#print axioms select_eleven34
#print axioms prepare_zeroed_inv34
#print axioms write_zeroed_inv34
#print axioms stages34
end AspisRefine.BorrowFix34
end
