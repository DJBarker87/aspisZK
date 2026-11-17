import AspisPoolTerminalRequestTransport
import contracts.CoreOptionResultCombinators_poolResultOk

set_option autoImplicit false
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- The entry at index one was actually borrowed and decoded by the Pool.
The header at index zero authenticates its policy; it contains no verifier id. -/
def registryEntryRead (accounts : Slice solana_account_info.AccountInfo)
    (id : Array U8 32#usize) : Prop :=
  ∃ a d back bytes,
    Slice.index_usize accounts 1#usize = .ok a ∧
    solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok d,back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref d = .ok bytes ∧
    ((∃ e, aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 bytes =
        .ok (.Ok e) ∧ e.verifier_program = id) ∨
     (∃ e, aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2 bytes =
        .ok (.Ok e) ∧ e.verifier_program = id))

set_option hygiene false in
macro "registry_try" : tactic => `(tactic| (
  obtain ⟨res,hres,h⟩ := bind_ok_inv _ _ _ h
  cases res
  case Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨pe,hpe,h⟩ := bind_ok_inv _ _ _ h
    simp at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h))

/-- V2's checked equality, independently of all loader/PDA checks. -/
theorem registry_v2_entry_id (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1)
    (entry : aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2)
    (generation : U64) (loader : solana_pubkey.Pubkey) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.verifier_selection_from_entry_v2 pool policy selection entry generation loader slot = .ok (.Ok auth)) :
    entry.verifier_program = selection.verifier_program := by
  unfold registry.verifier_selection_from_entry_v2 at h
  pool_take
  pool_take
  simp only [Aeneas.Std.lift,bind_ok] at h
  pool_take
  registry_try
  pool_take
  pool_reject_true
  pool_reject_true
  pool_reject_true
  exact pool_byte_array_eq_of_ne_false _ _ (by assumption)

/-- Successful V2 selection requires the registry entry to request an immutable verifier.
This is a stored field check, not a measurement of ProgramData. -/
theorem registry_v2_immutable_field (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1)
    (entry : aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2)
    (generation : U64) (loader : solana_pubkey.Pubkey) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.verifier_selection_from_entry_v2 pool policy selection entry generation loader slot = .ok (.Ok auth)) :
    entry.expected_upgrade_authority = Array.repeat 32#usize 0#u8 := by
  unfold registry.verifier_selection_from_entry_v2 at h
  pool_take
  pool_take
  simp only [Aeneas.Std.lift,bind_ok] at h
  pool_take
  registry_try
  pool_take
  pool_reject_true
  pool_reject_true
  pool_reject_true
  pool_reject_true
  pool_reject_true
  have hs : ¬ (entry.statement_version != selection.statement_version) = true := by
    intro hs
    rw [if_pos hs] at h
    pool_take
    simp at h
  rw [if_neg hs] at h
  pool_take
  pool_reject_true
  pool_take
  pool_reject_true
  pool_reject_true
  exact pool_byte_array_eq_of_ne_false _ _ (by assumption)

#print axioms registry_v2_immutable_field

open Lean Elab Tactic Meta in
elab "registry_take" : tactic => withoutRecover do
  withMainContext do
    let hid ← getFVarId (mkIdent `h)
    let ty ← whnf (← inferType (mkFVar hid))
    let some (_,lhs,_) := ty.eq? | throwError "not equality: {ty}"
    let fnName := (lhs.getAppFn.constName?.getD Name.anonymous)
    unless fnName.toString.endsWith ".bind" || fnName == ``Bind.bind do
      throwError "not a source bind: {fnName}"
  let h := mkIdent `h
  let x := mkIdent `x
  let y := mkIdent `y
  let hx := mkIdent `hx
  let hn := mkIdent `hnext
  evalTactic (← `(tactic| obtain ⟨$x:ident,$hx:ident,$hn:ident⟩ := bind_ok_inv _ _ _ $h:ident))
  evalTactic (← `(tactic| clear $h:ident))
  evalTactic (← `(tactic| have $h:ident := $hn:ident))
  evalTactic (← `(tactic| clear $hn:ident))
  withMainContext do
    let xid ← getFVarId x
    let ty ← inferType (mkFVar xid)
    if ty.isAppOf ``Prod then
      evalTactic (← `(tactic| rcases $x:ident with ⟨$x:ident,$y:ident⟩))
    withMainContext do
      let xid ← getFVarId x
      let ty ← inferType (mkFVar xid)
      if ty.isAppOf ``core.result.Result || ty.isAppOf ``Option || ty.isConstOf ``Bool then
        evalTactic (← `(tactic| cases $x:ident))

open Lean Elab Tactic Meta in
elab "registry_v2_finish" : tactic => withoutRecover <| withMainContext do
  let hid ← getFVarId (mkIdent `h)
  let ty ← whnf (← inferType (mkFVar hid))
  let some (_,lhs,_) := ty.eq? | throwError "not an equality"
  unless lhs.isAppOf ``registry.verifier_selection_from_entry_v2 do
    throwError "not the v2 entry helper"
  let h := mkIdent `h
  let he := mkIdent `he
  evalTactic (← `(tactic| have $he:ident := registry_v2_entry_id _ _ _ _ _ _ _ _ $h:ident))
  evalTactic (← `(tactic| (unfold registryEntryRead; exact ⟨_,_,_,_,by assumption,by assumption,by assumption,Or.inr ⟨_,by assumption,by assumption⟩⟩)))

open Lean Elab Tactic Meta in
elab "registry_if" : tactic => withoutRecover <| withMainContext do
  let hid ← getFVarId (mkIdent `h)
  let ty ← whnf (← inferType (mkFVar hid))
  let some (_,lhs,_) := ty.eq? | throwError "not equality: {ty}"
  unless lhs.isAppOf ``ite do throwError "not root if"
  let cs ← Term.exprToSyntax lhs.getAppArgs[1]!
  let h := mkIdent `h
  let hc := mkIdent `hc
  let cond := lhs.getAppArgs[1]!.consumeMData
  if let some (_,l,r) := cond.eq? then
    if (l.isConstOf ``Bool.true || l.isConstOf ``Bool.false) &&
        (r.isConstOf ``Bool.true || r.isConstOf ``Bool.false) then
      if l == r then
        evalTactic (← `(tactic| have $hc:ident : $cs:term := by decide))
        evalTactic (← `(tactic| rw [if_pos $hc:ident] at $h:ident))
      else
        evalTactic (← `(tactic| have $hc:ident : ¬ $cs:term := by decide))
        evalTactic (← `(tactic| rw [if_neg $hc:ident] at $h:ident))
      return
  evalTactic (← `(tactic| first
    | (have $hc:ident : $cs:term := by assumption; rw [if_pos $hc:ident] at $h:ident)
    | (have $hc:ident : ¬ $cs:term := by assumption; rw [if_neg $hc:ident] at $h:ident)
    | (by_cases $hc:ident : $cs:term <;> first
      | rw [if_pos $hc:ident] at $h:ident
      | rw [if_neg $hc:ident] at $h:ident)))

open Lean Elab Tactic Meta in
elab "registry_unfold_v2" : tactic => withoutRecover <| withMainContext do
  let hid ← getFVarId (mkIdent `h)
  let ty ← whnf (← inferType (mkFVar hid))
  let some (_,lhs,_) := ty.eq? | throwError "not equality: {ty}"
  unless lhs.isAppOf ``registry.authenticate_verifier_selection_v2 do throwError "not v2"
  let h := mkIdent `h
  evalTactic (← `(tactic| unfold registry.authenticate_verifier_selection_v2 at $h:ident))

open Lean Meta in
private def registryWhnf (e : Expr) : MetaM Expr :=
  withTransparency .all <| withCanUnfoldPred (fun _ info => pure
    (info.name != ``Aeneas.Std.Result.ok && info.name != ``Aeneas.Std.Result.fail &&
     info.name != ``Aeneas.Std.Result.div && info.name != ``Aeneas.Std.bind &&
     info.name != ``ite && info.name != ``registry.verifier_selection_from_entry_v2 &&
     info.name != ``registry.authenticate_verifier_selection_v2)) <| whnf e

open Lean Elab Tactic Meta in
elab "registry_reduce" : tactic => withoutRecover <| withMainContext do
  let hid ← getFVarId (mkIdent `h)
  let ty ← whnf (← inferType (mkFVar hid))
  let some (_,lhs,rhs) := ty.eq? | throwError "not equality"
  let mut next := lhs
  if let .letE _ _ v body _ := lhs then
    next := body.instantiate1 v
  else if (lhs.getAppFn.constName?.getD Name.anonymous).toString.endsWith ".bind" then
    let args := lhs.getAppArgs
    let action := args[args.size-2]!
    let value ← registryWhnf action
    if action.isAppOf ``core.result.Result.map_err &&
        (value.getAppFn.constName?.getD Name.anonymous).toString.endsWith ".bind" then
      let args := args.set! (args.size-2) value
      let expanded := mkAppN lhs.getAppFn args
      let goal ← (← getMainGoal).replaceLocalDeclDefEq hid (← mkEq expanded rhs)
      replaceMainGoal [goal]
      let h := mkIdent `h
      evalTactic (← `(tactic| rw [Aeneas.Std.bind_assoc] at $h:ident))
      return
    unless value.isAppOf ``Aeneas.Std.Result.ok do throwError "next action is not pure: {value}"
    let args := args.set! (args.size-2) value
    next := mkAppN lhs.getAppFn args
    let goal ← (← getMainGoal).replaceLocalDeclDefEq hid (← mkEq next rhs)
    replaceMainGoal [goal]
    let h := mkIdent `h
    evalTactic (← `(tactic| rw [Aeneas.Std.bind_ok] at $h:ident))
    return
  else
    next ← registryWhnf lhs
  if next == lhs then throwError "no head reduction"
  let goal ← (← getMainGoal).replaceLocalDeclDefEq hid (← mkEq next rhs)
  replaceMainGoal [goal]

open Lean Elab Tactic Meta in
elab "registry_contra" : tactic => withoutRecover <| withMainContext do
  let hid ← getFVarId (mkIdent `h)
  let ty ← whnf (← inferType (mkFVar hid))
  let some (_,lhs,_) := ty.eq? | throwError "not equality"
  unless lhs.isAppOf ``Aeneas.Std.Result.ok do throwError "not pure"
  let h := mkIdent `h
  evalTactic (← `(tactic| solve | simp at $h:ident))

open Lean Elab Tactic Meta in
elab "registry_result_ok" : tactic => withoutRecover <| withMainContext do
  let hid ← getFVarId (mkIdent `h)
  let ty ← whnf (← inferType (mkFVar hid))
  let some (_,lhs,_) := ty.eq? | throwError "not equality"
  unless (lhs.getAppFn.constName?.getD Name.anonymous).toString.endsWith ".bind" do throwError "not bind"
  let args := lhs.getAppArgs
  unless args[args.size-2]!.isAppOf ``core.result.Result.ok do throwError "not Result ok"
  let h := mkIdent `h
  let contract := mkIdent `okContract
  evalTactic (← `(tactic| rw [$contract:ident] at $h:ident))

open Lean Elab Tactic Meta in
elab "registry_finish_v1" : tactic => withoutRecover <| withMainContext do
  let selectionId ← getFVarId (mkIdent `selection)
  let expected ← mkAppM ``registry.VerifierSelectionV1.verifier_program #[mkFVar selectionId]
  let mut witness : Option FVarId := none
  for decl in ← getLCtx do
    let ty ← whnf decl.type
    if let some (_,lhs,rhs) := ty.eq? then
      if lhs.isAppOf ``core.array.equality.PartialEqArray.ne && rhs.isAppOf ``Aeneas.Std.Result.ok then
        if rhs.getAppArgs.back!.consumeMData.isConstOf ``Bool.false &&
            (← isDefEq lhs.getAppArgs.back! expected) then
          witness := some decl.fvarId
  let some fid := witness | throwError "not at the selected-id check"
  let eqn ← Term.exprToSyntax (mkFVar fid)
  let he := mkIdent `he
  evalTactic (← `(tactic| have $he:ident := pool_byte_array_eq_of_ne_false _ _ $eqn:term))
  evalTactic (← `(tactic| (unfold registryEntryRead; exact ⟨_,_,_,_,by assumption,by assumption,by assumption,Or.inl ⟨_,by assumption,by assumption⟩⟩)))

-- Finite control-flow traversal, leaving all codecs/SDK calls opaque.
set_option hygiene false in
macro "registry_walk" : tactic => `(tactic|
  repeat' first
  | registry_finish_v1
  | registry_v2_finish
  | registry_contra
  | registry_if
  | registry_result_ok
  | registry_reduce
  | registry_take
  | registry_unfold_v2)


/-- V2 provenance, proved separately to keep the branch proof focused. -/
theorem registry_v2_read
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (selection : registry.VerifierSelectionV1) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.authenticate_verifier_selection_v2 pool policy accounts selection slot = .ok (.Ok auth)) :
    registryEntryRead accounts selection.verifier_program := by
  unfold AspisContracts.CoreOptionResultCombinators.poolResultOk at okContract
  unfold registry.authenticate_verifier_selection_v2 at h
  registry_walk

#print axioms registry_v2_read

/-- Both registry policies force selection equality at the entry read. -/
theorem registry_selection_read
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (selection : registry.VerifierSelectionV1) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.authenticate_verifier_selection_v1 pool policy accounts selection slot = .ok (.Ok auth)) :
    registryEntryRead accounts selection.verifier_program := by
  unfold registry.authenticate_verifier_selection_v1 at h
  pool_take
  registry_try
  pool_take
  simp only [Aeneas.Std.lift,bind_ok] at h
  registry_if
  case pos => exact registry_v2_read okContract pool policy accounts selection slot auth h
  case neg =>
    unfold AspisContracts.CoreOptionResultCombinators.poolResultOk at okContract
    registry_walk

#print axioms registry_selection_read
#print axioms registry_v2_entry_id
end AspisRefine.Payment
