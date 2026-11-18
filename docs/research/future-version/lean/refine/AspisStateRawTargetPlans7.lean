import AspisStateRawTargetChecks7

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
    (pool : solana_pubkey.Pubkey)

include eqRow borrow

theorem initialize_lane_safe7 (master : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (owner : a.owner = (before a.key).copied_owner)
    (id : U8) (prep : processor.FreshPdaPreparationV1) (bump : U8)
    (h : pair_forest.plan_initialize_lane_v1 pool master a id = .ok (.Ok (prep,bump))) :
    Safe7 pool before a := by
  unfold pair_forest.plan_initialize_lane_v1 at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  trace_steps h
  all_goals exact fresh_safe7 eqRow before borrow pool a owner _ _ _ (by assumption)

open Lean Meta Elab Tactic in
elab "collect_safe7" eqRow:ident before:ident borrow:ident pool:ident owners:ident : tactic => withMainContext do
  let mut cmds : Array Syntax := #[]
  for decl in ← getLCtx do
    let ty := (← instantiateMVars decl.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!.consumeMData
    let rhs := ty.getAppArgs[2]!.consumeMData
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let returned := rhs.getAppArgs.back!
    unless returned.isAppOf ``core.result.Result.Ok do continue
    let args := lhs.getAppArgs
    let hp ← Term.exprToSyntax (mkFVar decl.fvarId)
    let f := lhs.getAppFn.constName?
    if f == some ``processor.plan_fresh_program_pda then
      let a ← Term.exprToSyntax args[0]!
      cmds := cmds.push (← `(tactic| have targetSafe7 := fresh_safe7 $eqRow $before $borrow $pool $a
        ($owners _ _ (by assumption)) _ _ _ $hp))
    if f == some ``pair_forest.plan_initialize_lane_v1 then
      let a ← Term.exprToSyntax args[2]!
      cmds := cmds.push (← `(tactic| have targetSafe7 := initialize_lane_safe7 $eqRow $before $borrow $pool _ $a
        ($owners _ _ (by assumption)) _ _ _ $hp))
  for cmd in cmds do evalTactic cmd

theorem initialize_plan_safe7 (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (plan : pair_forest.InitializePlanV1)
    (h : pair_forest.plan_initialize_accounts_v1 pool accounts = .ok (.Ok plan)) :
    ∀ slot : Usize, slot.val < 9 → ∀ a,
      Slice.index_usize accounts slot = .ok a → Safe7 pool before a := by
  unfold pair_forest.plan_initialize_accounts_v1 at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  trace_steps h
  all_goals
    try casesm* _ × _
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,
initialize_lane_index 0#usize 1#usize (by decide) (by rfl),
      initialize_lane_index 1#usize 2#usize (by decide) (by rfl),
      initialize_lane_index 2#usize 3#usize (by decide) (by rfl),
      initialize_lane_index 3#usize 4#usize (by decide) (by rfl),
      initialize_lane_index 4#usize 5#usize (by decide) (by rfl),
      initialize_lane_index 5#usize 6#usize (by decide) (by rfl),
      initialize_lane_index 6#usize 7#usize (by decide) (by rfl),
      initialize_lane_index 7#usize 8#usize (by decide) (by rfl)] at *
    collect_safe7 eqRow before borrow pool owners
    clear_write_tails6
    intro slot bound a input
    have casesSlot : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨
        slot.val = 4 ∨ slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
    rcases casesSlot with slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue | slotValue
    · have slotEq : slot = 0#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 1#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 2#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 3#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 4#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 5#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 6#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 7#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]
    · have slotEq : slot = 8#usize := by apply UScalar.val_eq_imp; simpa using slotValue
      subst slot
      simp_all only [Result.ok.injEq]

omit eqRow in
theorem read_range_safe7 (a : solana_account_info.AccountInfo) (len start stop : Usize)
    (bytes : Slice U8)
    (read : pair_forest.account_data_len_v1 a = .ok (.Ok len))
    (range : Checked len start stop bytes) (large : 208 < stop.val) :
    Safe7 pool before a := by
  intro marker
  have size := account_data_length before borrow a len read
  have markerSize := marker.2.1
  have fits := range.2.2
  omega

theorem checkpoint_target_safe7 (ma ca : solana_account_info.AccountInfo)
    (owner : ca.owner = (before ca.key).copied_owner)
    (lanes : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (h : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool ma lanes ca = .ok (.Ok plan)) :
    Safe7 pool before ca := by
  unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at h
  trace_steps h
  all_goals exact fresh_safe7 eqRow before borrow pool ca owner _ _ _ (by assumption)

theorem deposit_page_safe7
    (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (la current : solana_account_info.AccountInfo) (lane : PoolV1PairForestLaneStateV1)
    (sequence : U64) (mode : pair_forest.PairForestDepositPageModeV1) (tokenStart count : Usize)
    (currentInput : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok current)
    (h : pair_forest.select_deposit_page_mode_v1 pool accounts la current lane sequence = .ok (.Ok (mode,tokenStart,count))) :
    ∃ page, Slice.index_usize accounts (selected_deposit_page mode) = .ok page ∧
      Safe7 pool before page := by
  unfold pair_forest.select_deposit_page_mode_v1 at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    simp only [selected_deposit_page]
    first
    | (refine ⟨current,currentInput,?_⟩
       exact fresh_safe7 eqRow before borrow pool current (owners _ _ currentInput) _ _ _ (by assumption))
    | (refine ⟨current,currentInput,?_⟩
       exact validated_page_safe7 before borrow pool la current lane _ _ _ (by assumption))
    | (refine ⟨_,by assumption,?_⟩
       exact fresh_safe7 eqRow before borrow pool _ (owners _ _ (by assumption)) _ _ _ (by assumption))

omit eqRow in
theorem terminal_page_safe7
    (accounts : Slice solana_account_info.AccountInfo)
    (lane : PoolV1PairForestLaneStateV1) (withdrawal : Bool)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (h : pair_forest.plan_pair_forest_spend_layout_v1 pool accounts lane withdrawal hints = .ok (.Ok layout)) :
    ∃ page, Slice.index_usize accounts (selected_terminal_page layout) = .ok page ∧ Safe7 pool before page := by
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at h
  simp only [lift,bind_ok] at h
  layout_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    simp only [selected_terminal_page]
    refine ⟨_,by assumption,?_⟩
    first
    | exact zeroed_safe7 before borrow pool _ (by assumption)
    | exact validated_page_safe7 before borrow pool _ _ lane _ _ _ (by assumption)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @read_range_safe7
#check @checkpoint_target_safe7
#check @deposit_page_safe7
#check @terminal_page_safe7
#print axioms read_range_safe7
#print axioms checkpoint_target_safe7
#print axioms deposit_page_safe7
#print axioms terminal_page_safe7
#check @initialize_lane_safe7
#check @initialize_plan_safe7
#print axioms initialize_lane_safe7
#print axioms initialize_plan_safe7
end AspisRefine.State.RawTargets7
end
