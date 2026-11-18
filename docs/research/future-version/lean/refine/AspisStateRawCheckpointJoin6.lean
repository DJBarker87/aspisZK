import AspisStateRawCheckpoint6
noncomputable section
namespace AspisRefine.State.RawCheckpoint6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.Fold9 AspisRefine.State.Log5 AspisRefine.State.RawWriteStage5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "name_checkpoint_stage6" : tactic => withMainContext do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!
    unless lhs.isAppOf ``checkpointWrites do continue
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let returned := rhs.getAppArgs.back!
    let answer ← whnf (← mkAppM ``Prod.fst #[returned])
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let args := lhs.getAppArgs
    for (n,e) in #[(`checkpoint6,args[1]!),(`master6,args[2]!),(`length6,args[3]!),(`checkpointImage6,args[4]!),
        (`masterImage6,args[5]!),(`initial6,args[6]!),(`final6,← mkAppM ``Prod.snd #[returned])] do
      let name6 := mkIdent n
      let value ← Term.exprToSyntax e
      evalTactic (← `(tactic| (let $name6 := $value)))
    return
  throwError "missing actual checkpoint WRITE stage"

theorem checkpoint_computed_bounds6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r a : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : checkpointTrace solana pool accounts data rent r [] = .ok ((.Ok (),a),out)) :
    AllWriteBounds9 u s v w before out := by
  unfold checkpointTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    have he := Result.ok_injective h
    cases he
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    name_checkpoint_stage6
    have unique : processor.require_unique_accounts accounts = .ok (.Ok ()) := by assumption
    unfold create_checkpoint_account_if_needed_v1Trace at *
    obtain ⟨pre,creation,preEq⟩ := collect_inv _ Entry.pool [] initial6 _ _ (by assumption)
    have cpLength := checkpoint_length6 clone execute boundary u s v w visible before pool accounts _ _
      r _ pre _ checkpoint6 (by assumption) rent length6 borrow creation (by assumption)
    have masterStable := checkpoint_master_frame6 eqRow clone builders transfer execute boundary u s v w ur sr cr
      before pool accounts unique _ _ r _ pre _ creation master6
      (by simpa only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX] using
        (by assumption : Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok master6))
    obtain ⟨ms,read,fc,fm,wc,wm,output⟩ := checkpoint_suffix checkpoint6 master6 length6 checkpointImage6 masterImage6 initial6 final6 (by assumption)
    have mLength : ms.val = (fold u s v w before initial6 master6.key).copied_data.deref.val.length := by
      rw [preEq]
      simp only [List.nil_append]
      rw [masterStable]
      exact account_data_length before borrow master6 ms read
    have cLength : length6.val = (fold u s v w before initial6 checkpoint6.key).copied_data.deref.val.length := by
      rw [preEq]
      simpa only [List.nil_append] using cpLength
    have checked : CheckedWrites9 (R := processor.SolanaPoolCpiRuntimeV1) w (fold u s v w before initial6)
        [.WRITE checkpoint6 0#usize POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES (Array.to_slice checkpointImage6) (.Ok ()),
         .WRITE master6 0#usize POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES (Array.to_slice masterImage6) (.Ok ())] := by
      apply checked_from_entry5 u s v w writeBoundary
      intro e member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · have range := range_facts _ _ _ _ fc
        exact ⟨_,_,_,_,rfl,range.1,range.2.1,by rw [← cLength]; exact range.2.2,wc⟩
      · have range := range_facts _ _ _ _ fm
        exact ⟨_,_,_,_,rfl,range.1,range.2.1,by rw [← mLength]; exact range.2.2,wm⟩
    change AllWriteBounds9 u s v w before final6
    rw [output]
    apply checked_suffix_bounds9 u s v w before initial6 _ _ checked
    rw [preEq]
    simp [List.all_map,Entry.isWrite]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @checkpoint_computed_bounds6
#print axioms checkpoint_computed_bounds6
end AspisRefine.State.RawCheckpoint6
end
