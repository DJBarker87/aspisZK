import R2LCompileFields

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

abbrev PublicError := aspis_core.state_only_prefix.r0.Error
abbrev FieldsResult := core.result.Result Unit PublicError × alloc.vec.Vec U8

/-- Sequence fields without dropping the partial output on a Rust error. -/
def fieldsThen (values : List aspis_core.field.M31) (out : alloc.vec.Vec U8)
    (next : alloc.vec.Vec U8 → Result FieldsResult) : Result FieldsResult := do
  let (r, out1) ← fieldsRun values out
  match r with
  | .Ok _ => next out1
  | .Err e => ok (.Err e, out1)

/-- Pure-core normalization of the exact emitted Rust `?` expansion. -/
theorem unit_try_spec (r : core.result.Result Unit PublicError)
    (out : alloc.vec.Vec U8) (next : Result FieldsResult) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => next
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame PublicError) residual
        ok (r1, out)) =
    match r with
    | .Ok _ => next
    | .Err e => ok (.Err e, out) := by
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] <;> rfl

/-- The emitted form uses Std.bind directly; this equation normalizes that
head without unfolding any field serializer. -/
theorem unit_try_emitted_spec (r : core.result.Result Unit PublicError)
    (out : alloc.vec.Vec U8) (next : Result FieldsResult) :
    Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (fun cf =>
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => next
      | core.ops.control_flow.ControlFlow.Break residual =>
        Aeneas.Std.bind
          (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame PublicError) residual)
          (fun r1 => ok (r1, out))) =
    match r with
    | .Ok _ => next
    | .Err e => ok (.Err e, out) := by
  simpa only [Aeneas.Std.bind_tc_eq] using unit_try_spec r out next

/-- Tuple-level equation matching the emitter's destructuring bind. -/
theorem fields_then_spec (values : List aspis_core.field.M31)
    (out : alloc.vec.Vec U8) (next : alloc.vec.Vec U8 → Result FieldsResult) :
    (Aeneas.Std.bind (fieldsRun values out) fun (r, out1) =>
      Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (fun cf =>
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => next out1
        | core.ops.control_flow.ControlFlow.Break residual =>
          Aeneas.Std.bind
            (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame PublicError) residual)
            (fun r1 => ok (r1, out1)))) = fieldsThen values out next := by
  unfold fieldsThen
  apply congrArg (Aeneas.Std.bind (fieldsRun values out))
  funext pair
  rcases pair with ⟨r, out1⟩
  exact unit_try_emitted_spec r out1 (next out1)

/-- Ordered sequencing of independently checked field slices. -/
def chunksRun : List (List aspis_core.field.M31) → alloc.vec.Vec U8 → Result FieldsResult
  | [], out => ok (.Ok (), out)
  | xs :: rest, out => fieldsThen xs out (chunksRun rest)

#print axioms fields_then_spec
#print axioms unit_try_spec
#print axioms unit_try_emitted_spec
end PTOP.R2L.Compile
