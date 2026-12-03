import AspisRolloverStages30
import AspisGenesisStages29
import AspisGenesisWrite29

/-! Round 38. Source stages of the genesis deposit with a System-created page,
extracted from handler success on the ten-account slice. Selection with count
ten can only be `FreshGenesis` at start three; with the page owned by System
(and `pool ≠ system`) the preparation is `CreateOrAllocateSystemOwned`; its
preparation returns page index two and the created length of the copy, with the
copy accepted by `require_program_owned_zeroed_copy_v1`; the write stage then
succeeds on exactly that mode. The handler decomposition, the count and the
fresh-plan lemma are the generic round 29 and round 30 theorems. No byte list is
evaluated. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix29
open AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Selection with count ten is FreshGenesis at start three; the preparation is the
create-or-allocate one when the page (entry 2) is owned by System. -/
theorem select_ten38 (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool system : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (laneInfo pageInfo : solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (owner : pageInfo.owner = system) (different : pool ≠ system)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (sequence : U64) (is_native : Bool) (mode : pair_forest.PairForestDepositPageModeV1) (start : Usize)
    (success : pair_forest.select_deposit_page_mode_v1 pool accounts laneInfo pageInfo
      lane sequence is_native = .ok (.Ok (mode,start,10#usize))) :
    ∃ bump, mode = .FreshGenesis .CreateOrAllocateSystemOwned bump ∧ start = 3#usize ∧ is_native = false := by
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
         have created := plan_fresh_create30 eqRow pageInfo pool system _ _ _ systemId owner different
           ‹processor.plan_fresh_program_pda pageInfo pool _ _ = .ok (.Ok _)›
         exact ⟨_,by rw [created],rfl,rfl⟩)
  · simp only [ite_true,bind_ok] at success
    accepted_steps success
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective success)
      have impossible := congrArg (fun x => x.2.2.val) he
      norm_num [pair_forest.FOREST_NATIVE_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT,
        pair_forest.FOREST_NATIVE_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT,
        pair_forest.FOREST_NATIVE_DEPOSIT_ROLLOVER_ACCOUNT_COUNT,UScalar.ofNatCore_val_eq] at impossible

/-- The created-page genesis preparation returns page index two and the length of the
returned copy; the copy passed `require_program_owned_zeroed_copy_v1` and came from
`create_or_allocate_pda_copy_v1`, called with the payer (8), the page (2) and the
System program (9), and the genesis page number zero in the seeds. -/
theorem prepare_create_inv38 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (bump : U8) (token_start : Usize) (rent : solana_rent.Rent)
    (runtime runtime1 : processor.SolanaPoolCpiRuntimeV1)
    (idx : Usize) (len : Option Usize) (upd : Option U64)
    (success : pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry28 a) (a 1) (a 2)
      (.FreshGenesis .CreateOrAllocateSystemOwned bump) false token_start rent runtime =
      .ok (.Ok (idx,len,upd),runtime1)) :
    idx = 2#usize ∧ ∃ (copy : account_write.AccountCopyV1) (s : Slice U8),
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok s ∧
      len = some (alloc.vec.Vec.len copy.copied_data) ∧
      processor.create_or_allocate_pda_copy_v1 solana runtime (a 8) (a 2) (a 9) 8256#usize pool
        (PageSeeds30 s 0#u64 bump) = .ok (.Ok copy,runtime1) ∧
      pair_forest.require_program_owned_zeroed_copy_v1 (a 2) copy pool 8256#usize rent = .ok (.Ok ()) ∧
      processor.require_payer_and_system_program (a 8) (a 9) = .ok (.Ok ()) := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at success
  simp only [Bool.false_eq_true,ite_false,entry28_payer,entry28_system,bind_ok] at success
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
          exact ⟨page_index29,copy,s,hs,rfl,hpair,hr2,h0⟩

theorem write_genesis_create_inv38
    (a : Nat → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (created : Usize)
    (success : pair_forest.write_deposit_accounts_v1 (Entry28 a) 2#usize (some created)
      (.FreshGenesis .CreateOrAllocateSystemOwned bump) inputs = .ok (.Ok ())) :
    ∃ (prefixBytes : Array U8 128#usize) (laneLen : Usize),
      history.new_root_page_prefix_two_v1 (a 1).key 0#u64 0#u64 inputs.lane.tree.root
        inputs.append.root = .ok prefixBytes ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (128#usize).val ∧
        (128#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (128#usize).val ≤ created.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 2) 0#usize 128#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) := by
  have lane : Slice.index_usize (Entry28 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [Entry28,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (Entry28 a) 2#usize = .ok (a 2) := by
    simp [Entry28,Slice.index_usize]
  unfold pair_forest.write_deposit_accounts_v1 pair_forest.deposit_page_write_v1 at success
  simp only [lane,page,bind_ok,uncurry_apply_pair,lift,AspisRefine.BorrowFix12.lane_size12,
    pair_forest.created_or_account_data_len_v1] at success
  accepted_steps success
  rename_i s5 triple hdep s4 pg hpg s3 laneLen hl s2 hlf s1 hrf s0 u hw
  obtain ⟨prefixBytes,hprefix,htriple⟩ := bind_ok_inv _ _ _ hdep
  have tripleEq := Result.ok_injective htriple
  subst tripleEq
  have pgEq : pg = a 2 := Result.ok_injective (hpg.symm.trans page)
  subst pgEq
  have laneFit := range_fits17 laneLen (0#usize) (768#usize) (Array.to_slice inputs.next_lane_image) hlf
  unfold pair_forest.root_page_write_fits_v1 at hrf
  simp only [lift,bind_ok,AspisRefine.PoolHash27.prefix128_27] at hrf
  have pageFit := range_fits17 created (0#usize) (128#usize) (Array.to_slice prefixBytes) hrf
  unfold pair_forest.write_root_page_v1 at success
  simp only [lift,bind_ok,AspisRefine.PoolHash27.prefix128_27] at success
  exact ⟨prefixBytes,laneLen,hprefix,hl,laneFit,pageFit,hw,success⟩

#print axioms select_ten38
#print axioms prepare_create_inv38
#print axioms write_genesis_create_inv38

end AspisRefine.BorrowFix38
end
