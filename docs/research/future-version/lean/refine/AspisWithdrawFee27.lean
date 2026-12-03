import AspisWithdrawEntryCounter24
import AspisDepositVault16
import AspisWithdrawPrepare24
import AspisWithdrawStages24
import AspisFeeFold33

/-! Round 7. The fee withdrawal's account layout (19 accounts).

`plan_pair_forest_spend_layout_v1` asks a withdrawal for `token_start + 5 + has_fee + 1 + 1`
accounts (token_start 11, one verifier checkpoint, one delivery sysvar). On 18 accounts it forces
`has_fee = false` (`layout_same_page24`). `layout_same_page_fee27` is the 19-account case: the
count forces `has_fee = true`, the fee payout account sits at index 16 (token_start + 5), the
verifier checkpoint at 17 and the delivery sysvar at 18.

`handler_stages27` splits a successful handler run on 19 accounts into its stages (load, prepare,
verify, withdrawal settlement, fee settlement, writes). `prepare_fee27` is the prepare stage of a
fee withdrawal: the marker is the program-owned zeroed one, no account is created, the withdrawal
plan is `plan_terminal_withdrawal_v1`, and the fee plan is `plan_terminal_fee_v1` with the vault
balance reduced by the withdrawal amount first (`FeeAdjusted27`): prepare fails with
InsufficientVaultFunds unless the vault holds amount + fee. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee27
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable

/-- The 19-entry account tuple of a fee withdrawal, in the order the Pool reads it. -/
def Entry19 (a : Fin 19 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from (List.ofFn a) (by simp; scalar_tac)

/-- The fee withdrawal's layout: fee payout 16, verifier checkpoint 17, delivery sysvar 18. -/
def Layout19 (header : history.RootPageHeaderV1) : pair_forest.PairForestSpendLayoutV1 :=
  ⟨.SamePage header,4#usize,5#usize,6#usize,7#usize,9#usize,10#usize,some (17#usize),18#usize,11#usize⟩

theorem layout_same_page_fee27 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (lane : Lane12) (withdrawal hasFee is_native : Bool)
    (flag : withdrawal = true)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (n : Nat) (counter : lane.tree.next_leaf_index.val = n)
    (positive : 0 < n) (bounded : n+1 < 2^64) (samePage : n/256 = (n+1)/256)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (success : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry19 a) lane withdrawal hasFee is_native hints = .ok (.Ok layout)) :
    ∃ header, layout = Layout19 header ∧ hasFee = true ∧ is_native = false ∧
      pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some hints.current_page) = .ok (.Ok header) := by
  have at2 : Slice.index_usize (Entry19 a) 2#usize = .ok (a 2) := by simp [Entry19,Slice.index_usize]
  have at3 : Slice.index_usize (Entry19 a) 3#usize = .ok (a 3) := by simp [Entry19,Slice.index_usize]
  have width : Slice.len (Entry19 a) = 19#usize := by apply UScalar.eq_of_val_eq; simp [Entry19,Slice.len]
  have nonzero : lane.tree.next_leaf_index ≠ 0#u64 := by intro e; have bad := congrArg UScalar.val e; simp only [counter,UScalar.ofNatCore_val_eq] at bad; omega
  have nextValue : (U64.wrapping_add lane.tree.next_leaf_index (1#u64)).val = n+1 := by
    rw [U64.wrapping_add_val_eq,counter]
    simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def] using bounded)
  obtain ⟨current,currentOk,currentPage,_⟩ := AspisRefine.PoolHash2.root_location_success lane.tree.next_leaf_index
  obtain ⟨next,nextOk,nextPage,_⟩ := AspisRefine.PoolHash2.root_location_success (U64.wrapping_add lane.tree.next_leaf_index (1#u64))
  have pageEq : current.page_number = next.page_number := by
    apply UScalar.eq_of_val_eq
    rw [currentPage,nextPage,counter,nextValue,samePage]
  have w4_1 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize := usize_add_eq _ _ _ (by decide)
  have w4_2 : Usize.wrapping_add (4#usize) (2#usize) = 6#usize := usize_add_eq _ _ _ (by decide)
  have w4_3 : Usize.wrapping_add (4#usize) (3#usize) = 7#usize := usize_add_eq _ _ _ (by decide)
  have w4_5 : Usize.wrapping_add (4#usize) (5#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w4_6 : Usize.wrapping_add (4#usize) (6#usize) = 10#usize := usize_add_eq _ _ _ (by decide)
  have w4_7 : Usize.wrapping_add (4#usize) (7#usize) = 11#usize := usize_add_eq _ _ _ (by decide)
  have w16_1 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize := usize_add_eq _ _ _ (by decide)
  have w11_1 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize := usize_add_eq _ _ _ (by decide)
  have w5_0 : Usize.wrapping_add (5#usize) (0#usize) = 5#usize := usize_add_eq _ _ _ (by decide)
  have w5_1 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize := usize_add_eq _ _ _ (by decide)
  have w2_0 : Usize.wrapping_add (2#usize) (0#usize) = 2#usize := usize_add_eq _ _ _ (by decide)
  have w2_1 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize := usize_add_eq _ _ _ (by decide)
  have checkedTrue : Usize.checked_add (11#usize) (5#usize) = some (16#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  have checkedSix : Usize.checked_add (11#usize) (6#usize) = some (17#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  have checkedTwo : Usize.checked_add (11#usize) (2#usize) = some (13#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  have checkedThree : Usize.checked_add (11#usize) (3#usize) = some (14#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  unfold AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24 at thenRow
  have w13_1 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have w14_1 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have w15_1 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have w16_0 : Usize.wrapping_add (16#usize) (0#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have w17_1 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize := usize_add_eq _ _ _ (by decide)
  have w18_1 : Usize.wrapping_add (18#usize) (1#usize) = 19#usize := usize_add_eq _ _ _ (by decide)
  have count15 : pair_forest.require_exact_account_count (Entry19 a) (15#usize) = .ok (.Err solana_program_error.ProgramError.InvalidArgument) := by
    simp [pair_forest.require_exact_account_count,width]
  have count16 : pair_forest.require_exact_account_count (Entry19 a) (16#usize) = .ok (.Err solana_program_error.ProgramError.InvalidArgument) := by
    simp [pair_forest.require_exact_account_count,width]
  have count19 : pair_forest.require_exact_account_count (Entry19 a) (19#usize) = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,width]
  have count18 : pair_forest.require_exact_account_count (Entry19 a) (18#usize) = .ok (.Err solana_program_error.ProgramError.InvalidArgument) := by
    simp [pair_forest.require_exact_account_count,width]
  subst flag
  cases is_native <;> cases hasFee <;> unfold pair_forest.plan_pair_forest_spend_layout_v1 pair_forest.spend_layout_custody_count_v1 at success
  all_goals
    simp only [width,at2,at3,currentOk,nextOk,lift,bind_ok,ite_eq_right nonzero,ite_eq_left pageEq,
      Bool.false_eq_true,ite_false,ite_true,w4_1,w4_2,w4_3,w4_5,w4_6,w4_7,w5_0,w5_1,w2_0,w2_1,
      checkedTrue,checkedSix,checkedTwo,checkedThree,thenRow,core.option.Option.is_some,Option.isSome,core.convert.num.FromUsizeBool.from,
      w13_1,w14_1,w15_1,w16_1,w16_0,w17_1,w18_1,w11_1,count15,count16,count18,count19,core.result.Result.Insts.CoreOpsTry.branch] at success
    accepted_steps success
    all_goals
      have same := core.result.Result.Ok.inj (Result.ok_injective success)
      refine ⟨_,same.symm,rfl,rfl,?_⟩
      have hv0 := ‹pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some hints.current_page) = Result.ok _›
      rw [hv0]
      generalize ‹core.result.Result history.RootPageHeaderV1 solana_program_error.ProgramError› = y at *
      cases y with
      | Err e => simp at *
      | Ok v => simp_all

#print axioms layout_same_page_fee27

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem handler_stages27
    (pool : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry19 a) data slot rent runtime =
      .ok (.Ok (),runtimeOut)) :
    ∃ inputs layout marker withdrawal feePlan created runtime1 runtime2 verified,
    pair_forest.load_terminal_inputs_v1 pool (Entry19 a) data = .ok (.Ok inputs) ∧
    pair_forest.prepare_terminal_marker_v1 solana pool (Entry19 a) inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,feePlan,created),runtime1) ∧
    pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry19 a) inputs layout slot () = .ok (.Ok verified,()) ∧
    pair_forest.settle_terminal_withdrawal_v1 solana runtime1 (Entry19 a) (a 0) layout.token_start withdrawal =
      .ok (.Ok (),runtime2) ∧
    (match feePlan with
     | none => runtime2 = runtimeOut
     | some p => pair_forest.settle_terminal_fee_v1 solana runtime2 (Entry19 a) (a 0) layout.token_start
         inputs.withdrawal p = .ok (.Ok (),runtimeOut)) ∧
    pair_forest.write_terminal_accounts_v1 (Entry19 a) layout inputs.lane verified marker.encoded_marker created =
      .ok (.Ok ()) := by
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19,Slice.index_usize]
  unfold pair_forest.process_pair_forest_terminal_v1 at success
  obtain ⟨⟨result,run,hostValue⟩,call,done⟩ := bind_ok_inv _ _ _ success
  have equal := Result.ok_injective done
  have resultEq := congrArg Prod.fst equal
  have runtimeEq := congrArg Prod.snd equal
  dsimp only at resultEq
  subst result
  rw [Subsingleton.elim run runtimeOut] at call
  cases hostValue
  obtain ⟨inputs,layout,marker,withdrawal,feePlan,created,runtime1,runtime2,host1,verified,master,markerImage,
    loaded,prepared,verifiedOk,masterAt,settled,fee,encoded,writes⟩ :=
    AspisRefine.Pool.terminal_fee_stage solana
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry19 a) data slot rent runtime runtimeOut () () call
  have hm : master = a 0 := Result.ok_injective (masterAt.symm.trans at0)
  subst hm
  cases host1
  have enc : marker.encoded_marker = markerImage := by
    have h := encoded
    simp only [nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker] at h
    exact Result.ok_injective h
  rw [← enc] at writes
  exact ⟨inputs,layout,marker,withdrawal,feePlan,created,runtime1,runtime2,verified,loaded,prepared,verifiedOk,
    settled,fee,writes⟩

theorem marker_no_allocate27 (pool : solana_pubkey.Pubkey)
    (m0 m4 m5 m6 : solana_account_info.AccountInfo) (seeds : Slice (Slice U8))
    (planned ready : nullifier.PlannedPairForestNullifierMarkerV1) (created : Option Usize)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (preparation : planned.preparation = .PopulateProgramOwnedZeroed)
    (success : processor.create_pair_forest_nullifier_marker_if_needed_v1 solana runtime pool m0 seeds
      m4 m5 m6 planned rent = .ok (.Ok (ready,created),runtimeOut)) :
    ready = planned ∧ created = none := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at success
  simp [nullifier.PlannedPairForestNullifierMarkerV1.impl.preparation,preparation,
    nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
    nullifier.NullifierMarkerPreparationV1.read_discriminant,lift,bind_ok,
    Bool.false_eq_true,ite_false,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    exact ⟨(congrArg Prod.fst same).symm,(congrArg Prod.snd same).symm⟩

/-- The fee plan that prepare returns: the planned fee transfer `raw`, with its vault balance
reduced by the withdrawal amount when there is a withdrawal plan. Both subtractions are checked:
prepare fails (InsufficientVaultFunds) unless vault_before ≥ amount + fee. -/
def FeeAdjusted27 (withdrawal : Option vault.LegacyWithdrawalTransferPlanV1)
    (raw : vault.LegacyWithdrawalTransferPlanV1) (feePlan : Option vault.LegacyWithdrawalTransferPlanV1) : Prop :=
  match withdrawal with
  | none => feePlan = some raw
  | some w => ∃ v v1 : U64, U64.checked_sub raw.vault_before w.amount = some v ∧
      U64.checked_sub v raw.amount = some v1 ∧ feePlan = some {raw with vault_before := v, vault_after := v1}

theorem plan_withdrawal_spl_or_none27 (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (rent : solana_rent.Rent) (w : Option pair_forest.TerminalWithdrawalPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 pool accounts masterAccount master request start hints false rent = .ok (.Ok w)) :
    ∃ wOpt : Option vault.LegacyWithdrawalTransferPlanV1, w = wOpt.map .Spl := by
  unfold pair_forest.plan_terminal_withdrawal_v1 at h
  simp only [Bool.false_eq_true,ite_false] at h
  accepted_steps24 h
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective h)
    first | exact ⟨none,same.symm⟩ | exact ⟨some _,same.symm⟩

theorem plan_fee_spl27 (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (rent : solana_rent.Rent) (f : pair_forest.TerminalWithdrawalPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 pool accounts masterAccount master request start hints withdrawal false rent = .ok (.Ok f)) :
    ∃ raw : vault.LegacyWithdrawalTransferPlanV1, f = .Spl raw := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  simp only [Bool.false_eq_true,ite_false] at h
  accepted_steps24 h
  all_goals exact ⟨_,(core.result.Result.Ok.inj (Result.ok_injective h)).symm⟩

private theorem fee_after_spl_spec27
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (wOpt : Option vault.LegacyWithdrawalTransferPlanV1)
    (feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (rent : solana_rent.Rent)
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 pool accounts masterAcc master request
      start hints withdrawal true false (wOpt.map .Spl) rent = .ok (.Ok feePlan)) :
    ∃ (raw : vault.LegacyWithdrawalTransferPlanV1) (fOpt : Option vault.LegacyWithdrawalTransferPlanV1),
      feePlan = fOpt.map .Spl ∧
      pair_forest.plan_terminal_fee_v1 pool accounts masterAcc master request start hints withdrawal false rent =
        .ok (.Ok (.Spl raw)) ∧
      FeeAdjusted27 wOpt raw fOpt := by
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
  simp only [ite_true] at h
  obtain ⟨rf, hrf, h⟩ := bind_ok_inv _ _ _ h
  cases rf with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h
  | Ok fp =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨raw, rfl⟩ := plan_fee_spl27 _ _ _ _ _ _ _ _ _ _ hrf
    cases wOpt with
    | none =>
      simp only [Option.map_none] at h
      have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
      exact ⟨raw, some raw, hEq.symm, hrf, rfl⟩
    | some w0 =>
      simp only [Option.map_some, lift, bind_ok] at h
      cases h1 : U64.checked_sub raw.vault_before w0.amount with
      | none =>
        simp only [h1] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        cases Result.ok_injective h
      | some v =>
        simp only [h1] at h
        cases h2 : U64.checked_sub v raw.amount with
        | none =>
          simp only [h2] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          cases Result.ok_injective h
        | some v1 =>
          simp only [h2] at h
          have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
          exact ⟨raw, some {raw with vault_before := v, vault_after := v1}, hEq.symm, hrf, ⟨v, v1, h1, h2, rfl⟩⟩

theorem prepare_fee27 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) (owner : (a 4).owner = pool)
    (hasFee : inputs.has_fee = true)
    (notNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (selected : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry19 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
      .ok (.Ok (Layout19 header)))
    (success : pair_forest.prepare_terminal_marker_v1 solana pool (Entry19 a) inputs rent runtime =
      .ok (.Ok (Layout19 header,marker,withdrawal,feePlan,created),runtimeOut)) :
    marker.preparation = .PopulateProgramOwnedZeroed ∧ created = none ∧
    ∃ (masterBytes : Array U8 32#usize) (raw : vault.LegacyWithdrawalTransferPlanV1)
      (wOpt fOpt : Option vault.LegacyWithdrawalTransferPlanV1),
      withdrawal = wOpt.map .Spl ∧ feePlan = fOpt.map .Spl ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      pair_forest.plan_terminal_withdrawal_v1 pool (Entry19 a) (a 0) inputs.master inputs.request
        11#usize inputs.hints false rent = .ok (.Ok withdrawal) ∧
      pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request
        11#usize inputs.hints inputs.withdrawal false rent = .ok (.Ok (.Spl raw)) ∧
      FeeAdjusted27 wOpt raw fOpt := by
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19,Slice.index_usize]
  have at4 : Slice.index_usize (Entry19 a) 4#usize = .ok (a 4) := by simp [Entry19,Slice.index_usize]
  have at5 : Slice.index_usize (Entry19 a) 5#usize = .ok (a 5) := by simp [Entry19,Slice.index_usize]
  have at6 : Slice.index_usize (Entry19 a) 6#usize = .ok (a 6) := by simp [Entry19,Slice.index_usize]
  rw [hasFee] at selected
  unfold pair_forest.prepare_terminal_marker_v1 at success
  simp only [at0,notNative,hasFee,selected,Layout19,at4,at5,at6,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals
    try casesm* Unit
    have prep := marker_plan_owned24 pool (a 4) _ _ row owner (by assumption)
    have noAlloc := marker_no_allocate27 pool (a 0) (a 4) (a 5) (a 6) _ _ _ _ rent runtime runtimeOut prep (by assumption)
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    have markerEq := congrArg (fun x => x.2.1) same
    have planEq := congrArg (fun x => x.2.2.1) same
    have createdEq := congrArg (fun x => x.2.2.2.2) same
    have feeEq := congrArg (fun x => x.2.2.2.1) same
    dsimp only at markerEq planEq createdEq feeEq
    have hwp := ‹pair_forest.plan_terminal_withdrawal_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize inputs.hints false rent = Result.ok (core.result.Result.Ok _)›
    have hfa := ‹pair_forest.plan_terminal_fee_after_withdrawal_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize inputs.hints inputs.withdrawal true false _ rent = Result.ok (core.result.Result.Ok _)›
    subst planEq feeEq
    obtain ⟨wOpt, hwOpt⟩ := plan_withdrawal_spl_or_none27 _ _ _ _ _ _ _ _ _ hwp
    rw [hwOpt] at hfa
    obtain ⟨raw, fOpt, hfEq, hfp, hadj⟩ := fee_after_spl_spec27 _ _ _ _ _ _ _ _ _ _ _ hfa
    exact ⟨by rw [←markerEq,noAlloc.1]; exact prep, by rw [←createdEq]; exact noAlloc.2,
      _,raw,wOpt,fOpt,hwOpt,hfEq,by assumption,hwp,hfp,hadj⟩

#print axioms handler_stages27
#print axioms prepare_fee27
end AspisRefine.Fee27
end
