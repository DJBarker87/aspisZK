import AspisPaymentCodecTransport

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std

/-- Field reader correspondence on every four-byte image. -/
theorem field_byte_read_agreement (a : Array U8 4#usize) :
    AspisX2.aspis_core.field.M31.from_le_bytes a = AspisX1.aspis_core.field.M31.from_le_bytes a := by
  unfold AspisX2.aspis_core.field.M31.from_le_bytes AspisX1.aspis_core.field.M31.from_le_bytes
    AspisX2.aspis_core.field.P AspisX1.aspis_core.field.P
  rfl

#print axioms field_byte_read_agreement

section
unseal Aeneas.Std.Result
attribute [local implicit_reducible] Aeneas.Std.Result

/-- Refold an exposed ITree bind to the existing Result bind. -/
theorem itree_to_std {α β : Type} (r : Result α) (k : α → Result β) :
    Aeneas.Data.Coinductive.ITree.bind r k = Aeneas.Std.bind r k := rfl

#print axioms itree_to_std

/-- Normalization for ITree binds exposed by control-flow case splitting. -/
theorem itree_bind_ok {α β : Type} (x : α) (k : α → Result β) :
    Aeneas.Data.Coinductive.ITree.bind (.ok x : Result α) k = k x :=
  Aeneas.Std.bind_ok x k

theorem mapOuter_itree_bind {α β γ : Type} (f : β → γ) (r : Result α)
    (k : α → Result β) :
    mapOuter f (Aeneas.Data.Coinductive.ITree.bind r k) =
      Aeneas.Data.Coinductive.ITree.bind r (fun x => mapOuter f (k x)) :=
  mapOuter_bind f r k

#print axioms itree_bind_ok
#print axioms mapOuter_itree_bind
end

open Lean Elab Tactic Meta in
elab "codec_bind" : tactic => withoutRecover <| withMainContext do
  let type ← whnf (← getMainTarget)
  let some (_,lhs,rhs) := type.eq? | throwError "not equality"
  unless (lhs.getAppFn.constName?.getD Name.anonymous).toString.endsWith ".bind" &&
      (rhs.getAppFn.constName?.getD Name.anonymous).toString.endsWith ".bind" do
    throwError "not shared bind shape"
  let la := lhs.getAppArgs
  let ra := rhs.getAppArgs
  unless la.size ≥ 2 && ra.size ≥ 2 do throwError "not a binary bind application"
  unless ← withTransparency .reducible (isDefEq la[la.size-2]! ra[ra.size-2]!) do
    throwError "distinct source actions"
  logInfo m!"codec_bind {la[la.size-2]!.getAppFn} / {ra[ra.size-2]!.getAppFn}"
  evalTactic (← `(tactic| apply bind_same; intro x))

open Lean Elab Tactic Meta in
elab "codec_transport" : tactic => withoutRecover <| withMainContext do
  let type ← whnf (← getMainTarget)
  let some (_,lhs,rhs) := type.eq? | throwError "not equality"
  unless rhs.isAppOf ``mapOuter do throwError "not outer transport"
  let outer := rhs.getAppArgs
  let action := outer.back!
  let args := action.getAppArgs
  unless (action.getAppFn.constName?.getD Name.anonymous).toString.endsWith ".bind" &&
      args.size ≥ 2 do throwError "transport argument is not a visible bind"
  logInfo m!"codec_transport {args[args.size-2]!.getAppFn}"
  let proof ← mkAppM ``mapOuter_bind #[outer[outer.size-2]!,args[args.size-2]!,args.back!]
  let some (_,_,next) := (← inferType proof).eq? | throwError "not transport equality"
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs next)
  let tail ← mkAppM ``Eq.symm #[proof]
  let joined ← mkAppM ``Eq.trans #[goal,tail]
  (← getMainGoal).assign joined
  replaceMainGoal [goal.mvarId!]

open Lean Elab Tactic Meta in
elab "codec_pure" : tactic => withoutRecover <| withMainContext do
  let type ← whnf (← getMainTarget)
  let some (_,lhs,rhs) := type.eq? | throwError "not equality"
  unless lhs.isAppOf ``Aeneas.Std.Result.ok && rhs.isAppOf ``Aeneas.Std.Result.ok do
    throwError "not pure result shape"
  evalTactic (← `(tactic| rfl))

open Lean Elab Tactic Meta in
elab "codec_split" : tactic => withoutRecover <| withMainContext do
  let type ← whnf (← getMainTarget)
  let some (_,lhs,_) := type.eq? | throwError "not equality"
  let mut candidate := lhs
  if (lhs.getAppFn.constName?.getD Name.anonymous).toString.endsWith ".bind" then
    let args := lhs.getAppArgs
    unless args.size ≥ 2 do throwError "not a source bind"
    candidate := args[args.size-2]!
  let n := candidate.getAppFn.constName?.getD Name.anonymous
  unless n == ``ite || n.toString.contains "match" ||
      n.toString.endsWith ".casesOn" || n.toString.endsWith ".rec" do
    throwError "no visible control-flow branch"
  logInfo m!"codec_split {n}; types {← (← getLCtx).getFVarIds.mapM (fun d => do pure ((← inferType (mkFVar d)).getAppFn))}"
  evalTactic (← `(tactic| split))

open Lean Elab Tactic Meta in
elab "codec_cases" : tactic => withoutRecover <| withMainContext do
  for d in (← getLCtx).getFVarIds.reverse do
    let ty := (← whnf (← inferType (mkFVar d))).consumeMData
    if ty.isAppOf ``core.result.Result || ty.isAppOf ``core.ops.control_flow.ControlFlow ||
        ty.isConstOf ``AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind then
      logInfo m!"codec_cases {ty.getAppFn}"
      let goals ← (← getMainGoal).cases d
      replaceMainGoal (goals.toList.map (·.mvarId))
      return
  throwError "no inner result to split"

open Lean Elab Tactic Meta in
elab "codec_simp" : tactic => withoutRecover <| withMainContext do
  let before ← getMainTarget
  evalTactic (← `(tactic| simp_all only [field_byte_read_agreement,itree_to_std,itree_bind_ok,mapOuter_itree_bind,mapOuter_bind,bind_mapOuter,mapOuter_ok,
    Aeneas.Std.bind_tc_eq,Aeneas.Std.bind_assoc,Aeneas.Std.bind_ok,Aeneas.Std.lift,mapInner,id_eq,core.convert.FromSame.from,
    poolPoolV1PaymentStatementFormatError]))
  if (← getGoals).isEmpty then return
  if before == (← getMainTarget) then throwError "no simplification progress"

set_option hygiene false in
macro "codec_walk" : tactic => `(tactic|
  repeat' (first | codec_simp | codec_transport | codec_bind | codec_pure | codec_cases | codec_split))

/-- Both canonical digest readers preserve every outer effect. Their sole
inner rejection is NonCanonicalDigest. No canonicality premise is assumed. -/
theorem digest_read_agreement (a : Array U8 32#usize) :
    AspisX2.aspis_statement.atomic_statement.decode_digest_canonical a =
      mapDecoded id (fun _ => AspisX2.aspis_statement.atomic_statement.AtomicStatementError.NonCanonicalDigest)
        (AspisX1.aspis_statement.atomic_statement.decode_digest_canonical a) := by
  rw [mapDecoded_outer]
  unfold AspisX2.aspis_statement.atomic_statement.decode_digest_canonical
    AspisX1.aspis_statement.atomic_statement.decode_digest_canonical
  codec_walk

#print axioms digest_read_agreement
end AspisRefine.Payment.Codecs
