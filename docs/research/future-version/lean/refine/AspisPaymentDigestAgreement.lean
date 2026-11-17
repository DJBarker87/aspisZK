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

open Lean Elab Tactic Meta in
elab "codec_bind" : tactic => withoutRecover <| withMainContext do
  let type ← whnf (← getMainTarget)
  let some (_,lhs,rhs) := type.eq? | throwError "not equality"
  unless (lhs.getAppFn.constName?.getD Name.anonymous).toString.endsWith ".bind" &&
      (rhs.getAppFn.constName?.getD Name.anonymous).toString.endsWith ".bind" do
    throwError "not shared bind shape"
  evalTactic (← `(tactic| apply bind_same; intro x))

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
  if (lhs.getAppFn.constName?.getD Name.anonymous).toString.endsWith ".bind" then
    throwError "unmatched source action"
  evalTactic (← `(tactic| split))

open Lean Elab Tactic Meta in
elab "codec_cases" : tactic => withoutRecover <| withMainContext do
  for d in (← getLCtx).getFVarIds.reverse do
    let ty ← whnf (← inferType (mkFVar d))
    if ty.isAppOf ``core.result.Result || ty.isAppOf ``core.ops.control_flow.ControlFlow then
      let goals ← (← getMainGoal).cases d
      replaceMainGoal (goals.toList.map (·.mvarId))
      return
  throwError "no inner result to split"

open Lean Elab Tactic Meta in
elab "codec_simp" : tactic => withoutRecover <| withMainContext do
  let before ← getMainTarget
  evalTactic (← `(tactic| simp_all only [field_byte_read_agreement,mapOuter_bind,bind_mapOuter,mapOuter_ok,
    Aeneas.Std.bind_tc_eq,Aeneas.Std.bind_assoc,Aeneas.Std.bind_ok,Aeneas.Std.lift,mapInner,id_eq,core.convert.FromSame.from,
    poolPoolV1PaymentStatementFormatError]))
  if (← getGoals).isEmpty then return
  if before == (← getMainTarget) then throwError "no simplification progress"

set_option hygiene false in
macro "codec_walk" : tactic => `(tactic|
  repeat' (first | codec_simp | (rw [mapOuter_bind]) | codec_bind | codec_pure | codec_split | codec_cases))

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
