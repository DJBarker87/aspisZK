import AspisFeeL1Reduce30
import AspisWithdrawSourceDispatch24
import AspisWithdrawPrepare24
import AspisWithdrawSource24


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

local notation "verifierRuntime" => pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
theorem token_suffix19 (a : Fin 19 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry19 a) {start := 11#usize, «end» := 16#usize} = .ok (Token18 (V19 a)) := by
  simp [Entry19,Token18,V19,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    List.ofFn_succ,List.slice,Slice.drop]

theorem host_dispatch24_19 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (slot : U64)
    (auth : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (success : pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify
      () pool (a 0) (a 1) (a 2) inputs.master.verifier_policy (Registry18 (V19 a)) (a 9) (a 10)
      (VerifierCheckpoint18 (V19 a)) inputs.request slot = .ok (.Ok auth,())) :
    ∃ dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1,
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 (V19 a)) (a 9) (a 10) (VerifierCheckpoint18 (V19 a)) inputs.request slot = .ok (.Ok dispatch) ∧
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime dispatch
      (a 10) (a 0) (a 1) (a 2) (Registry18 (V19 a)) (a 9) (VerifierCheckpoint18 (V19 a)) () = .ok (.Ok auth,()) :=
  host_dispatch24 pool (V19 a) inputs slot auth success
theorem loaded_counter24F (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (cells : PoolCellBytes) (root : Execution21)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (Entry19 a) root)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry19 a) data = .ok (.Ok inputs)) :
    inputs.lane.tree.next_leaf_index.val =
      littleEndian1 (((root.pre (a 2).key).copied_data.deref.val.drop 88).take 8) := by
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19,Slice.index_usize]
  have at2 : Slice.index_usize (Entry19 a) 2#usize = .ok (a 2) := by simp [Entry19,Slice.index_usize]
  have laneCounter : ∀ id lane (x : core.result.Result Lane12 solana_program_error.ProgramError),
      pair_forest.decode_terminal_lane_box_v1 pool (a 0).key id (a 2) = .ok x →
      core.result.Result.Insts.CoreOpsTry.branch x = .ok (core.ops.control_flow.ControlFlow.Continue lane) →
      lane.tree.next_leaf_index.val = littleEndian1 (((root.pre (a 2).key).copied_data.deref.val.drop 88).take 8) := by
    intro id lane x observed hb
    cases x with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hb
      have e := core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hb)
      subst e
      unfold pair_forest.decode_terminal_lane_box_v1 at observed
      obtain ⟨r,hr,h1⟩ := bind_ok_inv _ _ _ observed
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h1
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h1
        have same := core.result.Result.Ok.inj (Result.ok_injective h1)
        subst same
        exact account_counter24 pool (a 0).key (a 2) id _ cells root.pre carried (entry _ _ at2) hr
  unfold pair_forest.load_terminal_inputs_v1 at success
  simp only [at0,at2,bind_ok] at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    apply laneCounter _ _ _ (by assumption)
    first | assumption | (unfold core.result.Result.Insts.CoreOpsTry.branch; assumption)

theorem prepare_layout24F (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.prepare_terminal_marker_v1 solana pool (Entry19 a) inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,feePlan,created),runtimeOut)) :
    ∃ is_native,
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry19 a) inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints =
        .ok (.Ok layout) := by
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19,Slice.index_usize]
  unfold pair_forest.prepare_terminal_marker_v1 at success
  simp only [at0,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals repeat' (source_option10 success <;> accepted_steps24 success)
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    have layoutEq := congrArg Prod.fst same
    dsimp only at layoutEq
    rw [←layoutEq]
    exact ⟨_,by assumption,by assumption⟩

theorem loaded_withdrawal24F (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (flag : inputs.withdrawal = true)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry19 a) data = .ok (.Ok inputs)) :
    ∃ pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1,
      inputs.request.public = .Withdrawal pub := by
  unfold pair_forest.load_terminal_inputs_v1 at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same] at flag ⊢
    first | exact ⟨_,rfl⟩ | cases flag

theorem terminal_plan24F (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (rent : solana_rent.Rent)
    (withdrawal : Option pair_forest.TerminalWithdrawalPlanV1)
    (publicEq : inputs.request.public = .Withdrawal pub)
    (success : pair_forest.plan_terminal_withdrawal_v1 pool (Entry19 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints false rent = .ok (.Ok withdrawal)) :
    ∃ (plan : vault.LegacyWithdrawalTransferPlanV1) (destination : solana_pubkey.Pubkey),
    withdrawal = some (.Spl plan) ∧
    solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok destination ∧
    vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
      (Token18 (V19 a)) destination pub.amount
      (some ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩) = .ok (.Ok plan) := by
  have end16 : Usize.wrapping_add (11#usize) (5#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have at4 : Slice.index_usize (Token18 (V19 a)) 4#usize = .ok (a 15) := by simp [Token18,Slice.index_usize,V19]
  unfold pair_forest.plan_terminal_withdrawal_v1 at success
  simp only [Bool.false_eq_true,ite_false,publicEq,end16,token_suffix19,at4,pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault,lift,bind_ok] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    exact ⟨_,_,same.symm,by assumption,by assumption⟩

theorem write_append24F (a : Fin 19 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (verified : pair_forest.TerminalVerifiedV1)
    (success : pair_forest.write_terminal_accounts_v1 (Entry19 a) (Layout19 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ())) :
    ∃ append, history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append := by
  have at2 : Slice.index_usize (Entry19 a) 2#usize = .ok (a 2) := by simp [Entry19,Slice.index_usize]
  unfold pair_forest.write_terminal_accounts_v1 pair_forest.terminal_page_write_v1 at success
  simp only [Layout19,at2,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,bind_ok] at success
  accepted_steps24 success
  all_goals exact ⟨_,by assumption⟩
theorem verifier_ranges24F (a : Fin 19 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry19 a) ⟨7#usize,9#usize⟩ = .ok (Registry18 (V19 a)) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry19 a) ⟨17#usize,18#usize⟩ = .ok (VerifierCheckpoint18 (V19 a)) := by
  constructor <;> simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Entry19,Registry18,VerifierCheckpoint18,V19,List.slice,Slice.eq_iff]

theorem verify_dispatch24F (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1) (slot : U64) (verified : pair_forest.TerminalVerifiedV1)
    (success : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry19 a) inputs (Layout19 header) slot () = .ok (.Ok verified,())) :
    ∃ dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1,
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 (V19 a)) (a 9) (a 10) (VerifierCheckpoint18 (V19 a)) inputs.request slot = .ok (.Ok dispatch) ∧
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime dispatch
      (a 10) (a 0) (a 1) (a 2) (Registry18 (V19 a)) (a 9) (VerifierCheckpoint18 (V19 a)) () =
        .ok (.Ok verified.authenticated,()) := by
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19,Slice.index_usize]
  have at1 : Slice.index_usize (Entry19 a) 1#usize = .ok (a 1) := by simp [Entry19,Slice.index_usize]
  have at2 : Slice.index_usize (Entry19 a) 2#usize = .ok (a 2) := by simp [Entry19,Slice.index_usize]
  have at9 : Slice.index_usize (Entry19 a) 9#usize = .ok (a 9) := by simp [Entry19,Slice.index_usize]
  have at10 : Slice.index_usize (Entry19 a) 10#usize = .ok (a 10) := by simp [Entry19,Slice.index_usize]
  have w7 : Usize.wrapping_add (7#usize) (2#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize := usize_add_eq _ _ _ (by decide)
  unfold pair_forest.verify_terminal_v1 at success
  simp only [Layout19,at0,at1,at2,at9,at10,w7,w17,(verifier_ranges24F a).1,(verifier_ranges24F a).2,lift,bind_ok] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    rw [←same]
    apply host_dispatch24_19
    first | assumption | simpa only [Subsingleton.elim (α := Unit) _ ()] using (by assumption)


end AspisRefine.FeeL1
end
