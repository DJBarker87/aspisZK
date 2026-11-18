import AspisStateRawTargetPlans7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

variable (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool system : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
include eqRow borrow owners systemId

theorem initialize_targets7 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : initializeTrace inst pool accounts data rent r [] = .ok ((.Ok (),s),out)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out → Safe7 pool before a := by
  have safe : ∀ slot : Usize, slot.val < 9 → ∀ a,
      Slice.index_usize accounts slot = .ok a → Safe7 pool before a := by
    unfold initializeTrace at h
    repeat' (trace_steps h; casesm _ × _)
    all_goals exact initialize_plan_safe7 eqRow before borrow pool accounts owners _ (by assumption)
  obtain ⟨created,master,lanes,pre,writes,_,_,logEq,facts⟩ :=
    initialize_source_facts eqRow inst pool system accounts data rent r s out systemId h
  intro a start stop bytes answer member
  rw [logEq] at member
  rcases List.mem_append.mp member with old | member
  · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
    cases bad
  · obtain ⟨slot,index,len,bound,idx,input,_⟩ := facts a start stop bytes answer member
    have same : index = slot := Result.ok_injective (idx.symm.trans (initialize_index slot bound))
    exact safe slot bound a (by rwa [← same])

open Lean Meta Elab Tactic in
elab "checkpoint_safe_fact7" eqRow:ident before:ident borrow:ident pool:ident owners:ident : tactic => withMainContext do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!
    unless lhs.isAppOf ``pair_forest.plan_pair_forest_checkpoint_accounts_v1 do continue
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let answer := rhs.getAppArgs.back!
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let args := lhs.getAppArgs
    let ma ← Term.exprToSyntax args[1]!
    let lanes ← Term.exprToSyntax args[2]!
    let ca ← Term.exprToSyntax args[3]!
    let plan ← Term.exprToSyntax answer.getAppArgs.back!
    let hp ← Term.exprToSyntax (mkFVar d.fvarId)
    evalTactic (← `(tactic| have checkpointSafe7 := checkpoint_target_safe7 $eqRow $before $borrow $pool
      $ma $ca ($owners _ _ (by assumption)) $lanes $plan $hp))
    return
  throwError "missing successful checkpoint plan"

theorem checkpoint_targets7 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : checkpointTrace inst pool accounts data rent r [] = .ok ((.Ok (),s),out)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out → Safe7 pool before a := by
  have cpSafe : ∀ ca, Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok ca →
      Safe7 pool before ca := by
    unfold checkpointTrace at h
    repeat' (trace_steps h; casesm _ × _)
    all_goals
      checkpoint_safe_fact7 eqRow before borrow pool owners
      intro ca input
      simp_all only [Result.ok.injEq]
  obtain ⟨ma,ca,cs,ms,ci,mi,pre,masterInput,checkpointInput,_,_,read,rc,rm,logEq,wc,wm⟩ :=
    checkpoint_source_facts eqRow inst pool system accounts data rent r s out systemId h
  intro a start stop bytes answer member
  rw [logEq] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with old | same | same
  · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
    cases bad
  · cases same
    exact cpSafe ca checkpointInput
  · cases same
    exact read_range_safe7 before borrow pool ma ms _ _ _ read rm (by simp [POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_targets7
#check @checkpoint_targets7
#print axioms initialize_targets7
#print axioms checkpoint_targets7
end AspisRefine.State.RawTargets7
end
