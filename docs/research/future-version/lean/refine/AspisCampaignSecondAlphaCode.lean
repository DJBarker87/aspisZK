import AspisCampaignSemanticVerifyCode
import AspisDigQueriesSource

/-! All-outcome Prepared source reification. Arithmetic and library calls stay
literal emitted Result computations, including their fail/div outcomes. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

def secondAlpha
  (t : aspis_r1_cost_probe.transcript.Transcript Unit)
  (v : aspis_r1_cost_probe.verifier.View) :
  DigCode (aspis_core.field.wide_exact.WideExact ×
    (aspis_r1_cost_probe.transcript.Transcript Unit))
  := do
  let i ← .ofResult (aspis_r1_cost_probe.transport.Variant.folds v.variant)
  if i = 2#usize
  then
    let i1 ← .ofResult (lift (Std.Usize.wrapping_add 32#usize 224#usize))
    let bytes := alloc.vec.Vec.with_capacity Std.U8 i1
    let a ← .ofResult (core.option.Option.unwrap v.folded_root)
    let s ← .ofResult (lift (Array.to_slice a))
    let bytes1 ← .ofResult (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s)
    let bytes2 ← .ofResult (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 v.round1)
    let s1 := alloc.vec.Vec.deref bytes2
    Transcript.scalar t 30#u8 s1 false
  else .done (aspis_core.field.wide_exact.WideExact.ZERO, t)

theorem secondAlpha_source (D : aspis_core.digest.Digest32 Unit)
    (t : Transcript.T) (v : aspis_r1_cost_probe.verifier.View) :
    (secondAlpha t v).run D = aspis_r1_cost_probe.verifier.second_alpha D t v := by
  unfold secondAlpha aspis_r1_cost_probe.verifier.second_alpha
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok,
    Transcript.scalar_source, Transcript.scalar_k_source, Transcript.queries_source, Transcript.start_source]
  repeat' first
    | rfl
    | (apply congrArg₂ (ite _))
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry,
        Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, Transcript.scalar_source, Transcript.scalar_k_source, Transcript.queries_source, Transcript.start_source])

#check @secondAlpha_source
#print axioms secondAlpha_source
end AspisCampaign.SemanticCode
end
