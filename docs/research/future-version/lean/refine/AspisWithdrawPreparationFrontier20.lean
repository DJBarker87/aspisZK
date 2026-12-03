import AspisWithdrawRelativeLayout20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def MarkerValue20 (masterBytes : Array U8 32#usize) (inputs : pair_forest.TerminalInputsV1)
    (pub : WithdrawalPublic18) : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1 :=
  ⟨.Withdrawal,masterBytes,inputs.master.identity.deployment_domain,pub.nullifier,
    inputs.checkpoint.checkpoint_sequence,inputs.checkpoint.global_root,
    inputs.request.verifier_profile,inputs.request.verifier_release⟩

/-- Corrected payer and System metadata passes the actual source precheck. -/
theorem payer_corrected20 (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo)
    (key : (raw 6).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader) :
    processor.require_payer_and_system_program (Accounts20 pool token loader system nativeLoader raw 5)
      (Accounts20 pool token loader system nativeLoader raw 6) = .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [processor.require_payer_and_system_program,Accounts20,Accounts19,systemId,nativeId,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,eqRow,key,lift,bind_tc_eq]

/-- The selected program-owned marker's two reads may reuse this same zero
image. The full address/encoded-marker plan is a separate obligation. -/
theorem marker_zero20 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (g : Guard14) (r : Release14)
    (owner : info.owner = pool) (signer : info.is_signer = false)
    (writable : info.is_writable = true) (executable : info.executable = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok g,r))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize)))) :
    nullifier.classify_nullifier_marker_account_v1 pool info = .ok (.Ok .PopulateProgramOwnedZeroed) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp only [nullifier.classify_nullifier_marker_account_v1,owner,signer,writable,executable,
    eqRow,borrow,read,array_len12,aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
    page_zero3,uncurry_apply_pair,bind_ok,decide_true,Bool.false_eq_true,ite_false,ite_true,bne_self_eq_false]

/-- Exact next source obligation after the proved layout and payer check.
It is a necessary condition, not a hypothesis of a successful-handler witness. -/
theorem preparation_requires_marker20 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (pub : WithdrawalPublic18) (masterBytes : Array U8 32#usize) (header : history.RootPageHeaderV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (prepared : pair_forest.PairForestSpendLayoutV1 × nullifier.PlannedPairForestNullifierMarkerV1 ×
      Option pair_forest.TerminalWithdrawalPlanV1 × Option pair_forest.TerminalWithdrawalPlanV1 × Option Usize)
    (requestPublic : inputs.request.public = .Withdrawal pub)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (notNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (layout : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
      .ok (.Ok (Layout18 header)))
    (payer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (success : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok prepared,runtimeOut)) :
    ∃ marker, nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 masterBytes inputs pub) = .ok (.Ok marker) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at4 : Slice.index_usize (Entry18 a) 4#usize = .ok (a 4) := by simp [Entry18,Slice.index_usize]
  have at5 : Slice.index_usize (Entry18 a) 5#usize = .ok (a 5) := by simp [Entry18,Slice.index_usize]
  have at6 : Slice.index_usize (Entry18 a) 6#usize = .ok (a 6) := by simp [Entry18,Slice.index_usize]
  have at17 : Slice.index_usize (Entry18 a) 17#usize = .ok (a 17) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.prepare_terminal_marker_v1 at success
  simp only [at0,notNative,layout,Layout18,at4,at5,at6,at17,payer,keyBytes,requestPublic,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at success
  obtain ⟨r2,hr2,h2⟩ := bind_ok_inv _ _ _ success
  cases r2 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h2
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h2
    obtain ⟨r3,hr3,h3⟩ := bind_ok_inv _ _ _ h2
    cases r3 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h3
    | Ok marker => exact ⟨marker,hr3⟩

theorem branch_ok20 {α β : Type _} (x : core.result.Result α β) (v : α)
    (h : core.result.Result.Insts.CoreOpsTry.branch x = .ok (core.ops.control_flow.ControlFlow.Continue v)) :
    x = core.result.Result.Ok v := by
  cases x with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at h
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have := core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective h)
    rw [this]

/-- Plain classification success cannot replace the marker address site. -/
theorem marker_plan_requires_address20 (pool : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo)
    (value : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (success : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool info value = .ok (.Ok marker)) :
    ∃ (master : solana_pubkey.Pubkey) (encoded : Array U8 32#usize) (key : solana_pubkey.Pubkey)
      (seed : Array U8 32#usize),
      solana_pubkey.Pubkey.new_from_array value.pool = .ok master ∧
      aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1.canonical_nullifier_encoding value = .ok encoded ∧
      nullifier.pool_v1_pair_forest_nullifier_marker_address pool master encoded = .ok (.Ok (key,seed)) := by
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at success
  accepted_steps success
  all_goals
    first
    | exact ⟨_,_,_,_,by assumption,by assumption,by assumption⟩
    | exact ⟨_,_,_,_,by assumption,by assumption,
        by have h := ‹nullifier.pool_v1_pair_forest_nullifier_marker_address pool _ _ = Result.ok _›
           rw [h]; congr 1; exact branch_ok20 _ _ (by assumption)⟩

#print axioms payer_corrected20
#print axioms marker_zero20
#print axioms preparation_requires_marker20
#print axioms marker_plan_requires_address20
end AspisRefine.BorrowFix20
end
