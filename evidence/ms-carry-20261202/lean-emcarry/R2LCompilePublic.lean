import R2LCompilePublicCore
import R2LCompileFrontier
import R2LCompileSemantic

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-- Serialize an optional field word after its exact one-byte presence flag. -/
def optionalWord (value : Option aspis_core.field.M31) (out : alloc.vec.Vec U8)
    (next : alloc.vec.Vec U8 → Result PublicBytesResult) : Result PublicBytesResult :=
  Aeneas.Std.bind (alloc.vec.Vec.push out
    (core.convert.num.FromU8Bool.from (core.option.Option.is_some value))) fun out1 =>
    match value with
    | none => next out1
    | some v => passPublic (fieldsRun [v] out1) next

/-- Serialize an optional eight-word digest after its presence flag. -/
def optionalDigest (value : Option (Array aspis_core.field.M31 8#usize))
    (out : alloc.vec.Vec U8) (next : alloc.vec.Vec U8 → Result PublicBytesResult) :
    Result PublicBytesResult :=
  Aeneas.Std.bind (alloc.vec.Vec.push out
    (core.convert.num.FromU8Bool.from (core.option.Option.is_some value))) fun out1 =>
    match value with
    | none => next out1
    | some v => passPublic (fieldsRun v.val out1) next

/-- Source order of the common late statement, public byte arrays, and relayer fee fields. -/
def publicSuffix (p : SemanticPublic) (out : alloc.vec.Vec U8) : Result PublicBytesResult :=
  Aeneas.Std.bind (appendBytes out
    (core.num.U64.to_le_bytes p.transition.live_snapshot.next_pair_index).val) fun out1 =>
  passPublic (chunksRun (frontierWords p.transition.live_snapshot.frontier) out1) fun out2 =>
  passPublic (fieldsRun p.transition.candidate_afterstate.next_root.val out2) fun out3 =>
  passPublic (chunksRun (frontierWords p.transition.candidate_afterstate.next_frontier) out3) fun out4 =>
  Aeneas.Std.bind (appendBytes out4 p.pool.val) fun out5 =>
  Aeneas.Std.bind (appendBytes out5 p.deployment_domain.val) fun out6 =>
  Aeneas.Std.bind (alloc.vec.Vec.push out6
    (core.convert.num.FromU8Bool.from (core.option.Option.is_some p.destination))) fun out7 =>
  Aeneas.Std.bind (match p.destination with
    | none => ok out7
    | some d => appendBytes out7 d.val) fun out8 =>
  Aeneas.Std.bind (appendBytes out8 (core.num.U32.to_le_bytes p.fee_amount).val) fun out9 =>
  Aeneas.Std.bind (appendBytes out9 p.fee_payout_token_account.val) fun out10 =>
  Aeneas.Std.bind (appendBytes out10 p.delivery_digest.val) fun out11 =>
  Aeneas.Std.bind (appendBytes out11 (core.num.U64.to_le_bytes p.anchor_sequence).val) fun out12 =>
  ok (.Ok out12)

/-- Byte serializer attached to the emitted declaration by public_bytes_spec.
Rust errors and every checked library failure are retained. -/
def publicRun (p : SemanticPublic) : Result PublicBytesResult :=
  Aeneas.Std.bind (aspis_statement.pool_v1.payment_relation.validate_fee p.fee_amount
    p.fee_payout_token_account) fun rfee =>
  Aeneas.Std.bind (core.result.Result.map_err
    r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError
    rfee ()) fun rfee1 =>
  Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch rfee1) fun cffee =>
  match cffee with
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec U8) (core.convert.FromSame aspis_core.state_only_prefix.r0.Error) residual
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let tag : U8 := match p.variant with
      | .PrivateTransfer => 0#u8
      | .Withdrawal => 1#u8
    Aeneas.Std.bind (alloc.vec.Vec.push (alloc.vec.Vec.new U8) tag) fun out =>
    passPublic (fieldsRun p.anchor.val out) fun out1 =>
    passPublic (fieldsRun p.nullifier.val out1) fun out2 =>
    passPublic (fieldsRun [p.asset_id] out2) fun out3 =>
    optionalDigest p.recipient out3 fun out4 =>
    passPublic (fieldsRun p.change.val out4) fun out5 =>
    optionalWord p.withdrawal_amount out5 (publicSuffix p)

/-- Full computation equation for both public constructors. This retains
errors and Aeneas outcomes; it is not a successful-serialization assumption. -/
theorem public_bytes_spec (pub : r0.Public) :
    r0.Public.public_bytes pub = publicRun (semanticView pub) := by
  unfold r0.Public.public_bytes
  rw [semantic_spec]
  cases pub <;>
    simp only [semanticView, Aeneas.Std.bind_ok, lift, fields_spec, frontier_spec,
      append_bytes_spec, Array.val_to_slice, public_try_spec,
      publicRun, optionalDigest, optionalWord, publicSuffix, passPublic]
  all_goals
    apply congrArg (Aeneas.Std.bind _)
    funext rfee
    apply congrArg (Aeneas.Std.bind _)
    funext rfee1
    apply congrArg (Aeneas.Std.bind _)
    funext cffee
    cases cffee with
    | Break residual => rfl
    | Continue _ =>
      repeat' first
        | rfl
        | (apply congrArg (Aeneas.Std.bind _)
           funext value
           first
           | (rcases value with ⟨r, out⟩
              simp only [Aeneas.Std.uncurry_apply_pair]
              cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
                Aeneas.Std.bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                Aeneas.Std.bind_tc_ok, core.convert.FromSame.from])
           | skip)

#print axioms public_bytes_spec
end PTOP.R2L.Compile
