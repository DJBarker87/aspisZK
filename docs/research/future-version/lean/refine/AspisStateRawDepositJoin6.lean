import AspisStateRawDepositBounds6
import AspisVaultWritePages6
noncomputable section
namespace AspisRefine.State.RawDeposit6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "name_deposit_plan6" : tactic => withMainContext do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!
    unless lhs.isAppOf ``pair_forest.plan_deposit_transfer_v1 do continue
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let answer := rhs.getAppArgs.back!
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let start ← Term.exprToSyntax lhs.getAppArgs[3]!
    let count ← Term.exprToSyntax lhs.getAppArgs[4]!
    let plan ← Term.exprToSyntax answer.getAppArgs.back!
    let sn := mkIdent `tokenStart6
    let cn := mkIdent `tokenCount6
    let pn := mkIdent `transferPlan6
    evalTactic (← `(tactic| (let $sn := $start; let $cn := $count; let $pn := $plan)))
    return
  throwError "missing actual deposit plan"

theorem deposit_computed_bounds6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r a : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : depositTrace solana pool accounts data rent r [] = .ok ((.Ok (),a),out)) :
    AllWriteBounds9 u s v w before out := by
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    have he := Result.ok_injective h
    cases he
    simp only [Result.ok.injEq] at *
    name_deposit_stage6 writtenIndex createdLength selectedMode loadedInputs initialWrites finalWrites
    name_deposit_plan6
    have planned : pair_forest.plan_deposit_transfer_v1 pool accounts loadedInputs tokenStart6 tokenCount6 =
      .ok (.Ok transferPlan6) := by assumption
    have unique := deposit_plan_unique6 pool accounts loadedInputs tokenStart6 tokenCount6 transferPlan6 planned
    unfold prepare_deposit_writable_page_v1Trace at *
    obtain ⟨pre,prepareSource,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    have preparedFrame := prepared_frame6 eqRow clone builders transfer execute boundary u s v w ur sr cr
      before pool accounts unique _ _ selectedMode rent _ _ pre writtenIndex createdLength
      (by simpa only [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX] using (by assumption : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok _)) prepareSource
    have preparedLength := prepared_copy_length6 clone execute boundary u s v w visible before pool accounts
      _ _ selectedMode rent _ _ pre writtenIndex createdLength
      (by simpa only [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX] using (by assumption : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok _)) prepareSource
    have preparedIndex := prepared_deposit_page_index (logged solana) pool accounts _ _ selectedMode rent
      _ _ writtenIndex createdLength prepareSource
    have selected : (selected_deposit_page selectedMode).val < tokenStart6.val ∧ 2 ≤ tokenStart6.val :=
      selected_page_prefix6 pool accounts _ _ loadedInputs.lane loadedInputs.append.root_sequence selectedMode
        tokenStart6 tokenCount6 (by assumption)
    have settled := deposit_settlement_frame6 eqRow metas clone u s v w unsignedCopy before pool accounts loadedInputs
      tokenStart6 tokenCount6 transferPlan6 planned _ _ _ initialWrites (by assumption)
    have stableLane (la : solana_account_info.AccountInfo)
        (input : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la) :
        fold u s v w before initialWrites la.key = before la.key := by
      rw [settled 1#usize la (by simp only [UScalar.ofNatCore_val_eq]; omega)
        (by simpa only [pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX] using input),preEq]
      simp only [List.nil_append]
      exact preparedFrame.1 1#usize la (by decide)
        (by simpa only [pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX] using input)
    have laneLengths : ∀ la ll,
        Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la →
        pair_forest.account_data_len_v1 la = .ok (.Ok ll) →
        ll.val = (fold u s v w before initialWrites la.key).copied_data.deref.val.length := by
      intro la ll input read
      rw [stableLane la input]
      exact account_data_length before borrow la ll read
    have pageLengths : ∀ pa pl pi la pw pe,
        Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la →
        pair_forest.deposit_page_write_v1 selectedMode writtenIndex la.key loadedInputs = .ok (pi,pw,pe) →
        Slice.index_usize accounts pi = .ok pa →
        pair_forest.created_or_account_data_len_v1 createdLength pa = .ok (.Ok pl) →
        pl.val = (fold u s v w before initialWrites pa.key).copied_data.deref.val.length := by
      intro pa pl pi la pw pe hla hpage hpa read
      have selectedIndex : pi = writtenIndex := deposit_page_write_index selectedMode writtenIndex la.key loadedInputs pi pw pe hpage
      have pageBound : pi.val < tokenStart6.val := by rw [selectedIndex,preparedIndex]; exact selected.1
      rw [settled pi pa pageBound hpa,preEq]
      simp only [List.nil_append]
      cases hc : createdLength with
      | none =>
        rw [hc] at read
        rw [preparedFrame.2 hc]
        exact account_data_length before borrow pa pl read
      | some n =>
        simp only [hc,pair_forest.created_or_account_data_len_v1] at read
        have lenEq : pl = n := (core.result.Result.Ok.inj (Result.ok_injective read)).symm
        rw [lenEq]
        exact preparedLength n hc pa (by rwa [← selectedIndex])
    obtain ⟨suffix,output,checked⟩ := deposit_stage_lengths6 u s v w writeBoundary before initialWrites finalWrites
      accounts writtenIndex createdLength selectedMode loadedInputs laneLengths pageLengths (by assumption)
    change AllWriteBounds9 u s v w before finalWrites
    rw [output]
    apply checked_suffix_bounds9 u s v w before initialWrites suffix _ checked
    unfold settle_deposit_transfer_v1Trace at *
    obtain ⟨post,_,postEq⟩ := collect_inv _ Entry.pool _ initialWrites _ _ (by assumption)
    rw [postEq,preEq]
    simp [List.all_append,List.all_map,Entry.isWrite]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_computed_bounds6
#print axioms deposit_computed_bounds6
end AspisRefine.State.RawDeposit6
end
