import R2LMaterialRejectionLoop

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- A Rust error short-circuits at the state returned by its sampler. The outer
Result, including visible external effects, is left untouched. -/
def sampleThen {A B S : Type}
    (sample : Result ((core.result.Result A StateOnlyMaskBuildError) × S))
    (next : A → S → Result ((core.result.Result B StateOnlyMaskBuildError) × S)) :
    Result ((core.result.Result B StateOnlyMaskBuildError) × S) := do
  let (r, state) ← sample
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue a => next a state
  | core.ops.control_flow.ControlFlow.Break residual => do
    let out ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      B (core.convert.FromSame StateOnlyMaskBuildError) residual
    ok (out, state)

/-- Isolated pure Try/control-flow normalization; no sampler is evaluated. -/
theorem try_state {A B E S : Type} (r : core.result.Result A E) (state : S)
    (next : A → Result ((core.result.Result B E) × S)) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue a => next a
      | core.ops.control_flow.ControlFlow.Break residual => do
        let out ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          B (core.convert.FromSame E) residual
        ok (out, state)) =
      match r with
      | .Ok a => next a
      | .Err e => ok (.Err e, state) := by
  cases r <;> with_unfolding_all (simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from])

/-- Four ordered field samplers. A later coordinate is never requested after an
error; all rejected candidates, external failures and final states are retained. -/
def sampleQM31 {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : Profile21SourceExpander H) :=
  sampleThen (rejectM31 dg 16 self) fun a s1 =>
  sampleThen (rejectM31 dg 16 s1) fun b s2 =>
  sampleThen (rejectM31 dg 16 s2) fun c s3 =>
  sampleThen (rejectM31 dg 16 s3) fun d s4 =>
    ok (core.result.Result.Ok ({c0 := {a := a, b := b}, c1 := {a := c, b := d}} :
      aspis_core.field.QM31), s4)

/-- Direct Rust-result semantics of the operational sequencing combinator.
This separate pure equation classifies both outcomes without inspecting effects. -/
theorem sampleThen_match {A B S : Type}
    (sample : Result ((core.result.Result A StateOnlyMaskBuildError) × S))
    (next : A → S → Result ((core.result.Result B StateOnlyMaskBuildError) × S)) :
    sampleThen sample next = (do
      let (r, state) ← sample
      match r with
      | .Ok a => next a state
      | .Err e => ok (.Err e, state)) := by
  unfold sampleThen
  apply congrArg (fun k => Aeneas.Std.bind sample k)
  funext pair
  rcases pair with ⟨r, state⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- Complete equation for the exact emitted qm31, with no success assumption. -/
theorem qm31 {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : Profile21SourceExpander H) :
    Profile21SourceExpander.qm31 dg self = sampleQM31 dg self := by
  unfold Profile21SourceExpander.qm31 sampleQM31
  simp only [m31, sampleThen_match, bind_tc_eq]
  apply congrArg (fun k => Aeneas.Std.bind (rejectM31 dg 16 self) k)
  funext pair
  rcases pair with ⟨r, st1⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, aspis_core.field.CM31.new, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (rejectM31 dg 16 st1) k)
  funext pair
  rcases pair with ⟨r, st2⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, aspis_core.field.CM31.new, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (rejectM31 dg 16 st2) k)
  funext pair
  rcases pair with ⟨r, st3⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, aspis_core.field.CM31.new, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (rejectM31 dg 16 st3) k)
  funext pair
  rcases pair with ⟨r, st4⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, aspis_core.field.CM31.new, uncurry_apply_pair]
  all_goals first | rfl | skip

#print axioms sampleThen_match

#print axioms try_state

#print axioms qm31
end PTOP.R2L.Material
end
