import AspisVaultWriteInit6
import AspisStateHandlerLogs5

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
open AspisRefine.State.Log5

open Lean Meta Elab Tactic in
elab "select_initialize_stage6" : tactic => withMainContext do
  for decl in ← getLCtx do
    let ty := (← instantiateMVars decl.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!.consumeMData
    unless lhs.isAppOf ``initializeWrites do continue
    let args := lhs.getAppArgs
    let created ← Term.exprToSyntax args[2]!
    let master ← Term.exprToSyntax args[3]!
    let lanes ← Term.exprToSyntax args[4]!
    evalTactic (← `(tactic| refine ⟨$created,$master,$lanes,?_⟩))
    return
  throwError "no actual initialize WRITE stage"

/-- All COMPUTED successful AS8I WRITEs, with their actual admission and
length provenance. Slot 0 is master, slots 1--8 are lanes. -/
theorem initialize_source_facts {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (program system : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    ∃ (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
      (lanes : Slice (Array U8 768#usize)) (pre : List (CallRecord R)) (writes : List (Entry R)),
      pair_forest.require_initialize_accounts_zeroed_v1 program accounts created rent = .ok (.Ok ()) ∧
      initializeWrites accounts created master lanes (pre.map Entry.pool) = .ok (.Ok (),out) ∧
      out = pre.map Entry.pool ++ writes ∧
      ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ writes →
        ∃ slot index len,
          slot.val < 9 ∧
          pair_forest.initialize_created_account_index_v1 slot = .ok index ∧
          Slice.index_usize accounts index = .ok a ∧
          (a.owner = program ∨ a.owner = system) ∧
          pair_forest.initialize_data_len_v1 accounts created slot = .ok (.Ok len) ∧
          Checked len start stop bytes ∧ answer = .Ok () ∧
          account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) := by
  unfold initializeTrace nativeInitializeTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    have owners : ∀ slot : Usize, slot.val < 9 → ∀ a,
        Slice.index_usize accounts slot = .ok a → a.owner = program ∨ a.owner = system := by
      first
      | exact initialize_plan_owners eqRow program system accounts _ systemId (by assumption)
      | exact native_initialize_plan_owners eqRow program system accounts _ _ systemId (by assumption)
    obtain ⟨writes,writeEq,facts⟩ := initialize_log_ranges (R := R) _ _ _ _ _ _ (by assumption)
    try unfold create_initialize_accounts_v1Trace at *
    try unfold create_native_initialize_accounts_v1Trace at *
    obtain ⟨pre,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    select_initialize_stage6
    refine ⟨pre,writes,by assumption,?_,?_,?_⟩
    · rw [← logEq]
      assumption
    · exact writeEq.trans (congrArg (fun log => log ++ _) logEq)
    · intro a start stop bytes answer member
      obtain ⟨slot,index,len,bound,hidx,input,read,range,answerEq,success⟩ :=
        facts a start stop bytes answer member
      have same : index = slot := Result.ok_injective
        (hidx.symm.trans (initialize_index slot bound))
      have owner := owners slot bound a (by rwa [same] at input)
      exact ⟨slot,index,len,bound,hidx,input,owner,read,range,answerEq,success⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_source_facts
#print axioms initialize_source_facts
end AspisRefine.Pool.VaultConfig.Write6
end
