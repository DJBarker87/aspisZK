import AspisCampaignSecondAlphaCode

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

def preparedNew
  (sem : aspis_r1_cost_probe.r1_semantic.Verified Unit)
  (v : aspis_r1_cost_probe.verifier.View) (hash : Unit)
  (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
  DigCode ((core.result.Result aspis_r1_cost_probe.verifier.Prepared
    aspis_r1_cost_probe.verifier.Error) × (Array
    aspis_core.field.wide_exact.WideExact 29#usize))
  := do
  let a ← .ofResult (aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state
      dummy sem.transcript)
  let t ← Transcript.start a v.variant
  let (gamma, t1) ← Transcript.scalar t 27#u8 v.y1 true
  let a1 ← .ofResult (aspis_core.field.wide_exact.WideExact.to_le_bytes v.inactive)
  let s ← .ofResult (lift (Array.to_slice a1))
  let (kappa, t2) ← Transcript.scalar t1 28#u8 s false
  let (alpha0, t3) ← Transcript.scalar t2 29#u8 v.round0 false
  let (we, t4) ← secondAlpha t3 v
  let i ← .ofResult (aspis_r1_cost_probe.transport.Variant.folds v.variant)
  if i = 2#usize
  then
    let (r, t5) ← Transcript.queries t4 31#u8 v.final_message
    let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← .ofResult (lift (Std.U8.wrapping_add 31#u8 1#u8))
      let s1 ← .ofResult (lift (Array.to_slice (Std.Array.empty Std.U8)))
      let (rho, t6) ← Transcript.scalar_k t5 i1 s1
      let g1 ← .ofResult (aspis_r1_cost_probe.weights.powers 29#usize gamma)
      let r1 ← .ofResult (aspis_r1_cost_probe.verifier.prepared_claim
          dummy sem v.y1 v.inactive g1 kappa)
      let cf1 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r1)
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        .done (core.result.Result.Ok
          {
            variant := v.variant,
            roots := sem.roots,
            gamma,
            kappa,
            alpha := (Array.make 2#usize [ alpha0, we ]),
            rho,
            queries := val,
            semantic_alpha := sem.alpha,
            z := sem.z,
            claim := val1,
            state := t6.state
          }, g1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame
            aspis_r1_cost_probe.verifier.Error) residual)
        .done (r2, g1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame
          aspis_r1_cost_probe.verifier.Error) residual)
      .done (r1, g)
  else
    let (r, t5) ← Transcript.queries t4 30#u8 v.final_message
    let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← .ofResult (lift (Std.U8.wrapping_add 30#u8 1#u8))
      let s1 ← .ofResult (lift (Array.to_slice (Std.Array.empty Std.U8)))
      let (rho, t6) ← Transcript.scalar_k t5 i1 s1
      let g1 ← .ofResult (aspis_r1_cost_probe.weights.powers 29#usize gamma)
      let r1 ← .ofResult (aspis_r1_cost_probe.verifier.prepared_claim
          dummy sem v.y1 v.inactive g1 kappa)
      let cf1 ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r1)
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        .done (core.result.Result.Ok
          {
            variant := v.variant,
            roots := sem.roots,
            gamma,
            kappa,
            alpha := (Array.make 2#usize [ alpha0, we ]),
            rho,
            queries := val,
            semantic_alpha := sem.alpha,
            z := sem.z,
            claim := val1,
            state := t6.state
          }, g1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame
            aspis_r1_cost_probe.verifier.Error) residual)
        .done (r2, g1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame
          aspis_r1_cost_probe.verifier.Error) residual)
      .done (r1, g)

theorem preparedNew_source (D : aspis_core.digest.Digest32 Unit)
    (sem : aspis_r1_cost_probe.r1_semantic.Verified Unit) (v : aspis_r1_cost_probe.verifier.View) (hash : Unit) (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    (preparedNew sem v hash g).run D = aspis_r1_cost_probe.verifier.Prepared.new D sem v hash g := by
  cases hash
  unfold preparedNew aspis_r1_cost_probe.verifier.Prepared.new
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    run_ite, run_controlFlow, run_pair, uncurry, Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok,
    Transcript.scalar_source, Transcript.scalar_k_source, Transcript.queries_source, Transcript.start_source, secondAlpha_source]
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x)
    | (split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
        DigCode.run, run_ite, run_controlFlow, run_pair, uncurry,
        Aeneas.Std.bind_assoc, bind_tc_eq, bind_ok, Transcript.scalar_source, Transcript.scalar_k_source, Transcript.queries_source, Transcript.start_source, secondAlpha_source])

#check @preparedNew_source
#print axioms preparedNew_source
end AspisCampaign.SemanticCode
end
