import R2LAttemptTranscript

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

/-- The pure Rust try boundary, separated from parsing and digest computation. -/
theorem semantic_parse_continue {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8)
    (parsed : core.result.Result (Slice U8) r1_wire.Error) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch parsed
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        r1_wire.SemanticTranscript.sample_block_validated dg self row framed
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Array U8 32#usize) (core.convert.FromSame r1_wire.Error) residual
        ok (r, self)) =
    (match parsed with
      | .Ok _ => (semanticSampleProgram self row framed).run dg self.hash
      | .Err e => ok (.Err e, self)) := by
  cases parsed <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_eq, bind_ok, semantic_sample_block_validated_spec]

/-- Complete unvalidated source block equation. A wrong row bypasses parsing;
parse rejection preserves state and performs no digest call. Parser Aeneas
failures propagate, and success uses the byte-exact three-read program. -/
theorem semantic_sample_block_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8) :
    r1_wire.SemanticTranscript.sample_block dg self row framed =
    (if row != self.next_row then ok (core.result.Result.Err (r1_wire.Error.RowOrder self.next_row row), self)
     else do
      let parsed ← r1_wire.parse_record row framed
      match parsed with
      | .Ok _ => (semanticSampleProgram self row framed).run dg self.hash
      | .Err e => ok (.Err e, self)) := by
  unfold r1_wire.SemanticTranscript.sample_block
  split
  · rfl
  · apply congrArg (fun f => r1_wire.parse_record row framed >>= f)
    funext parsed
    exact semantic_parse_continue dg self row framed parsed

/-- Lift a sampler through a Rust result, preserving rejection and the
post-sampling transcript. A sampler failure remains an Aeneas failure. -/
def semanticSampleResult {A S : Type} (sample : Array U8 32#usize → Result A)
    (r : core.result.Result (Array U8 32#usize) r1_wire.Error) (state : S) :
    Result ((core.result.Result A r1_wire.Error) × S) :=
  match r with
  | .Ok block => do
    let value ← sample block
    ok (.Ok value, state)
  | .Err e => ok (.Err e, state)

theorem semantic_challenge_continue {A S : Type}
    (sample : Array U8 32#usize → Result A)
    (r : core.result.Result (Array U8 32#usize) r1_wire.Error) (state : S) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let value ← sample val
        ok (core.result.Result.Ok value, state)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          A (core.convert.FromSame r1_wire.Error) residual
        ok (error, state)) = semanticSampleResult sample r state := by
  cases r <;> simp only [semanticSampleResult, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_eq, bind_ok]

/-- Full semantic scalar wrapper. The parser and emitted base-p sampler remain
exact computations; no canonicality, distribution or success premise is added. -/
theorem semantic_scalar_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8) :
    r1_wire.SemanticTranscript.semantic dg self row framed =
    (if row > 24#u8 then ok (core.result.Result.Err r1_wire.Error.InvalidRow, self)
     else do
       let (r, self1) ← r1_wire.SemanticTranscript.sample_block dg self row framed
       semanticSampleResult sampler.qm31_sample r self1) := by
  unfold r1_wire.SemanticTranscript.semantic
  split
  · rfl
  · apply congrArg (fun f => r1_wire.SemanticTranscript.sample_block dg self row framed >>= f)
    funext p
    rcases p with ⟨r, self1⟩
    exact semantic_challenge_continue sampler.qm31_sample r self1

/-- Validated records skip the parser, not row-order validation. The supplied
record fields are used literally, without assuming how the record was built. -/
theorem semantic_validated_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (record : r1_wire.ValidatedRecord) :
    r1_wire.SemanticTranscript.semantic_validated dg self record =
    (if record.row > 24#u8 then ok (core.result.Result.Err r1_wire.Error.InvalidRow, self)
     else do
       let (r, self1) ← (semanticSampleProgram self record.row record.framed).run dg self.hash
       semanticSampleResult sampler.qm31_sample r self1) := by
  simp only [r1_wire.SemanticTranscript.semantic_validated,
    r1_wire.ValidatedRecord.impl.row, r1_wire.ValidatedRecord.impl.framed,
    bind_tc_eq, bind_ok, semantic_sample_block_validated_spec]
  split
  · rfl
  · apply congrArg (fun f => (semanticSampleProgram self record.row record.framed).run dg self.hash >>= f)
    funext p
    rcases p with ⟨r, self1⟩
    exact semantic_challenge_continue sampler.qm31_sample r self1

/-- Typed continuation congruence for a whole block result. This pure core
also preserves Aeneas failure before the Rust-result continuation is entered. -/
theorem semantic_block_lift {A S : Type}
    (block : Result ((core.result.Result (Array U8 32#usize) r1_wire.Error) × S))
    (sample : Array U8 32#usize → Result A) :
    (do
      let (r, state) ← block
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let value ← sample val
        ok (core.result.Result.Ok value, state)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          A (core.convert.FromSame r1_wire.Error) residual
        ok (error, state)) =
    (do
      let (r, state) ← block
      semanticSampleResult sample r state) := by
  apply congrArg (fun f => block >>= f)
  funext p
  rcases p with ⟨r, state⟩
  exact semantic_challenge_continue sample r state

/-- The two permitted circle rows retain their distinct sampler row labels.
Every other row is rejected before any parser, digest or scalar computation. -/
theorem semantic_circle_validated_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (record : r1_wire.ValidatedRecord) :
    r1_wire.SemanticTranscript.circle_validated dg self record =
    (match record.row with
     | 25#uscalar => do
       let (r, self1) ← r1_wire.SemanticTranscript.sample_block_validated dg self record.row record.framed
       semanticSampleResult (fun block => sampler.circle_sample block .First) r self1
     | 26#uscalar => do
       let (r, self1) ← r1_wire.SemanticTranscript.sample_block_validated dg self record.row record.framed
       semanticSampleResult (fun block => sampler.circle_sample block .Second) r self1
     | _ => ok (core.result.Result.Err r1_wire.Error.InvalidRow, self)) := by
  simp only [r1_wire.SemanticTranscript.circle_validated,
    r1_wire.ValidatedRecord.impl.row, r1_wire.ValidatedRecord.impl.framed, bind_ok]
  exact congrArg
    (fun f : aspis_core.r0_transcript.CircleRow →
      Result ((core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
        r1_wire.SemanticTranscript H) =>
      match record.row with
      | 25#uscalar => f .First
      | 26#uscalar => f .Second
      | _ => ok (core.result.Result.Err r1_wire.Error.InvalidRow, self))
    (funext (fun which => semantic_block_lift
      (r1_wire.SemanticTranscript.sample_block_validated dg self record.row record.framed)
      (fun block => sampler.circle_sample block which)))

/-- Unvalidated circle sampling performs the same labelled sampler lift after
sample_block, so its parse and row-order failures remain in the result. -/
theorem semantic_circle_reference_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8) :
    r1_wire.SemanticTranscript.challenge_reference_circle_point dg self row framed =
    (match row with
     | 25#uscalar => do
       let (r, self1) ← r1_wire.SemanticTranscript.sample_block dg self row framed
       semanticSampleResult (fun block => sampler.circle_sample block .First) r self1
     | 26#uscalar => do
       let (r, self1) ← r1_wire.SemanticTranscript.sample_block dg self row framed
       semanticSampleResult (fun block => sampler.circle_sample block .Second) r self1
     | _ => ok (core.result.Result.Err r1_wire.Error.InvalidRow, self)) := by
  unfold r1_wire.SemanticTranscript.challenge_reference_circle_point
  exact congrArg
    (fun f : aspis_core.r0_transcript.CircleRow →
      Result ((core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
        r1_wire.SemanticTranscript H) =>
      match row with
      | 25#uscalar => f .First
      | 26#uscalar => f .Second
      | _ => ok (core.result.Result.Err r1_wire.Error.InvalidRow, self))
    (funext (fun which => semantic_block_lift
      (r1_wire.SemanticTranscript.sample_block dg self row framed)
      (fun block => sampler.circle_sample block which)))

#print axioms semantic_circle_reference_spec
#print axioms semantic_block_lift
#print axioms semantic_circle_validated_spec
#print axioms semantic_validated_spec
#print axioms semantic_scalar_spec
#print axioms semantic_challenge_continue
#print axioms semantic_parse_continue
#print axioms semantic_sample_block_spec
end PTOP.R2L
end
