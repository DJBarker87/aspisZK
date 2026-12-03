import R2LCompileFieldsChain

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

abbrev PublicBytesResult := core.result.Result (alloc.vec.Vec U8) PublicError

/-- Propagate a checked fields/frontier result to the public serializer.
A Rust error discards the temporary output, as the exact source does. -/
def passPublic (run : Result FieldsResult)
    (next : alloc.vec.Vec U8 → Result PublicBytesResult) : Result PublicBytesResult :=
  Aeneas.Std.bind run fun (r, out) =>
    match r with
    | .Ok _ => next out
    | .Err e => ok (.Err e)

/-- Pure-core equation for the public serializer's exact `?` expansion. -/
theorem public_try_spec (r : core.result.Result Unit PublicError)
    (next : Result PublicBytesResult) :
    Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (fun cf =>
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => next
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame PublicError) residual) =
    match r with
    | .Ok _ => next
    | .Err e => ok (.Err e) := by
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    Aeneas.Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    Aeneas.Std.bind_tc_ok] <;> rfl

/-- Tuple-level propagation equation for the exact emitted public serializer. -/
theorem pass_public_spec (run : Result FieldsResult)
    (next : alloc.vec.Vec U8 → Result PublicBytesResult) :
    (Aeneas.Std.bind run fun (r, out) =>
      Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) (fun cf =>
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => next out
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec U8) (core.convert.FromSame PublicError) residual)) =
    passPublic run next := by
  unfold passPublic
  apply congrArg (Aeneas.Std.bind run)
  funext pair
  rcases pair with ⟨r, out⟩
  exact public_try_spec r (next out)

#print axioms pass_public_spec
#print axioms public_try_spec
end PTOP.R2L.Compile
