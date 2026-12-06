import AspisVaultWriteLogRanges6
import AspisVaultWriteOwnership6

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

theorem initialize_lane_owner (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program master system : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (id : U8) (prep : processor.FreshPdaPreparationV1) (bump : U8)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : pair_forest.plan_initialize_lane_v1 program master a id = .ok (.Ok (prep,bump))) :
    a.owner = program ∨ a.owner = system := by
  unfold pair_forest.plan_initialize_lane_v1 at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
  trace_steps h
  all_goals exact fresh_input_owner eqRow a program _ system _ _ systemId (by assumption)

open Lean Meta Elab Tactic in
elab "initialize_owner_facts6" eqRow:ident system:ident systemId:ident : tactic => withMainContext do
  let eqExpr ← Term.elabTerm eqRow none
  let systemExpr ← Term.elabTerm system none
  let systemIdExpr ← Term.elabTerm systemId none
  let mut proofs : Array Expr := #[]
  for decl in ← getLCtx do
    let ty := (← instantiateMVars decl.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!.consumeMData
    let rhs := ty.getAppArgs[2]!.consumeMData
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let returned := rhs.getAppArgs.back!
    unless returned.isAppOf ``core.result.Result.Ok do continue
    let value := returned.getAppArgs.back!
    let args := lhs.getAppArgs
    let f := lhs.getAppFn.constName?
    if f == some ``processor.plan_fresh_program_pda then
      proofs := proofs.push (← mkAppM ``fresh_input_owner
        #[eqExpr,args[0]!,args[1]!,args[2]!,systemExpr,args[3]!,value,systemIdExpr,mkFVar decl.fvarId])
    if f == some ``pair_forest.plan_initialize_lane_v1 then
      let prep ← mkAppM ``Prod.fst #[value]
      let bump ← mkAppM ``Prod.snd #[value]
      proofs := proofs.push (← mkAppM ``initialize_lane_owner
        #[eqExpr,args[0]!,args[1]!,systemExpr,args[2]!,args[3]!,prep,bump,systemIdExpr,mkFVar decl.fvarId])
  if proofs.isEmpty then throwError "no successful source owner checks"
  let mut goal ← getMainGoal
  for proof in proofs do
    let pending ← goal.assert `sourceOwner (← inferType proof) proof
    let (_,next) ← pending.intro1
    goal := next
  replaceMainGoal [goal]

theorem initialize_plan_owners (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program system : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : pair_forest.plan_initialize_accounts_v1 program accounts = .ok (.Ok plan)) :
    ∀ slot : Usize, slot.val < 9 → ∀ a,
      Slice.index_usize accounts slot = .ok a → a.owner = program ∨ a.owner = system := by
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
    initialize_owner_facts6 eqRow system systemId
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

theorem native_initialize_plan_owners (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program system : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (plan : pair_forest.InitializePlanV1)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : pair_forest.plan_native_initialize_accounts_v1 program accounts rent = .ok (.Ok plan)) :
    ∀ slot : Usize, slot.val < 9 → ∀ a,
      Slice.index_usize accounts slot = .ok a → a.owner = program ∨ a.owner = system := by
  unfold pair_forest.plan_native_initialize_accounts_v1 at h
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
    initialize_owner_facts6 eqRow system systemId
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

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_lane_owner
#check @initialize_plan_owners
#print axioms initialize_lane_owner
#print axioms initialize_plan_owners
end AspisRefine.Pool.VaultConfig.Write6
end
