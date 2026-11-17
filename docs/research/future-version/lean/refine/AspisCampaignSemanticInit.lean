import AspisCampaignCircleValidated

/-! Bind-by-bind source reification, retaining pure partial operations. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

def semanticInit
  (hash : Unit) (public_bytes : Slice Std.U8) (c1_root : Array Std.U8 32#usize) :
  DigCode (core.result.Result (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit)
    aspis_r1_cost_probe.r1_wire.Error)
  := do
  let i := Slice.len public_bytes
  let r ← .ofResult (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i)
  let r1 ← .ofResult (core.result.Result.map_err
      (aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError
      dummy) r ())
  let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r1)
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 0#u8 ])))
    let a ← .ofResult (lift (core.num.U32.to_le_bytes val))
    let s1 ← .ofResult (lift (Array.to_slice a))
    let s2 ← .ofResult (lift (Array.to_slice c1_root))
    let s3 ← .ofResult (lift (Array.to_slice
        (Array.make 5#usize [
          aspis_r1_cost_probe.r1_wire.DOMAIN, s, s1, public_bytes, s2
          ])))
    let a1 ← .call s3 .done
    .done (core.result.Result.Ok { state := a1, hash, next_row := 0#u8 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit) (core.convert.FromSame
      aspis_r1_cost_probe.r1_wire.Error) residual)

/-- All outcomes, with no acceptance or sampler-success premise. -/
theorem semanticInit_source (D : aspis_core.digest.Digest32 Unit)
    (hash : Unit) (pub : Slice U8) (root : DigestBytes) :
    (semanticInit hash pub root).run D = aspis_r1_cost_probe.r1_wire.SemanticTranscript.new D hash pub root := by
  cases hash
  unfold semanticInit aspis_r1_cost_probe.r1_wire.SemanticTranscript.new
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, SemanticTranscript.sample_block_source, semanticValidated_source, circleValidated_source])

#check @semanticInit_source
#print axioms semanticInit_source
end AspisCampaign.SemanticCode
end
