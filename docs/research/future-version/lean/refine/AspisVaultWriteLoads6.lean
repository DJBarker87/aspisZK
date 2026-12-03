import AspisVaultWritePages6

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Combined30
open aspis_statement.pool_v1.pair_forest_accounts

theorem deposit_lane_box_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program master : solana_pubkey.Pubkey) (id : U8)
    (a : solana_account_info.AccountInfo) (lane : PoolV1PairForestLaneStateV1)
    (h : pair_forest.decode_deposit_lane_box_v1 program master id a = .ok (.Ok lane)) :
    a.owner = program := by
  unfold pair_forest.decode_deposit_lane_box_v1 at h
  trace_steps h
  all_goals exact decoded_lane_owner eqRow program master id a true _ (by assumption)

theorem terminal_lane_box_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program master : solana_pubkey.Pubkey) (id : U8)
    (a : solana_account_info.AccountInfo) (lane : PoolV1PairForestLaneStateV1)
    (h : pair_forest.decode_terminal_lane_box_v1 program master id a = .ok (.Ok lane)) :
    a.owner = program := by
  unfold pair_forest.decode_terminal_lane_box_v1 at h
  trace_steps h
  all_goals exact invariant_lane_owner eqRow program master id a true _ (by assumption)

theorem deposit_loaded_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.DepositInputsV1)
    (h : pair_forest.load_deposit_inputs_v1 program accounts data = .ok (.Ok inputs)) :
    ∃ a, Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok a ∧
      a.owner = program := by
  unfold pair_forest.load_deposit_inputs_v1 at h
  trace_steps h
  all_goals
    refine ⟨_,by assumption,?_⟩
    exact deposit_lane_box_owner eqRow program _ _ _ _ (by assumption)

theorem terminal_loaded_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (h : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs)) :
    ∃ a, Slice.index_usize accounts 2#usize = .ok a ∧ a.owner = program := by
  unfold pair_forest.load_terminal_inputs_v1 at h
  trace_steps h
  all_goals
    refine ⟨_,by assumption,?_⟩
    exact terminal_lane_box_owner eqRow program _ _ _ _ (by assumption)

theorem continue_result {A E : Type} (r : core.result.Result A E) (a : A)
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue a)) : r = .Ok a := by
  cases r <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]

open Lean Meta Elab Tactic in
elab "restore_continue6" : tactic => withMainContext do
  for decl in ← getLCtx do
    let ty := (← instantiateMVars decl.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!.consumeMData
    let rhs := ty.getAppArgs[2]!.consumeMData
    unless lhs.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch do continue
    let r := lhs.getAppArgs.back!
    unless r.isFVar do continue
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let value := rhs.getAppArgs.back!
    unless value.isAppOf ``core.ops.control_flow.ControlFlow.Continue do continue
    let proof ← mkAppM ``continue_result #[r,value.getAppArgs.back!,mkFVar decl.fvarId]
    let stx ← Term.exprToSyntax proof
    evalTactic (← `(tactic| have sourceResult := $stx; cases sourceResult))
    return
  throwError "no source Continue result to restore"

def selected_terminal_page (layout : pair_forest.PairForestSpendLayoutV1) : Usize :=
  match layout.page with
  | .Rollover index _ => index
  | _ => 3#usize

/-- The spend layout checks the Pool owner of the writable current or next
page, including genesis and rollover. No owner fact is supplied by a caller. -/
theorem terminal_page_input_owner
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : PoolV1PairForestLaneStateV1) (withdrawal hasFee is_native : Bool)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (h : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hasFee is_native hints = .ok (.Ok layout)) :
    ∃ page, Slice.index_usize accounts (selected_terminal_page layout) = .ok page ∧ page.owner = program := by
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at h
  simp only [lift,bind_ok] at h
  layout_steps h
  all_goals
    repeat' restore_continue6
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    simp only [selected_terminal_page]
    refine ⟨_,by assumption,?_⟩
    first
    | exact program_owner eqRow _ program true (by assumption)
    | exact zeroed_page_owner eqRow program _ (by assumption)
    | exact validated_page_owner eqRow program _ _ lane _ _ _ (by assumption)

theorem terminal_page_selected_index
    (layout : pair_forest.PairForestSpendLayoutV1) (key : solana_pubkey.Pubkey)
    (root : Array aspis_core.field.M31 8#usize)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (index : Usize) (write : pair_forest.RootPageWriteV1) (error : error.PoolV1ProgramError)
    (h : pair_forest.terminal_page_write_v1 layout.page key root afterstate = .ok (index,write,error)) :
    index = selected_terminal_page layout := by
  cases pageEq : layout.page <;> simp only [pair_forest.terminal_page_write_v1,pageEq] at h
  all_goals
    accepted_steps h
    have hi := congrArg Prod.fst (Result.ok_injective h)
    simpa only [selected_terminal_page,pageEq] using hi.symm

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_lane_box_owner
#check @terminal_lane_box_owner
#check @deposit_loaded_lane_owner
#check @terminal_loaded_lane_owner
#check @continue_result
#check @terminal_page_input_owner
#check @terminal_page_selected_index
#print axioms deposit_lane_box_owner
#print axioms terminal_lane_box_owner
#print axioms deposit_loaded_lane_owner
#print axioms terminal_loaded_lane_owner
#print axioms continue_result
#print axioms terminal_page_input_owner
#print axioms terminal_page_selected_index
end AspisRefine.Pool.VaultConfig.Write6
end
