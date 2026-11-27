import AspisParserPrepareHandoff
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
noncomputable section

/-- Actual post-View continuation, preserving semantic rejection, the hook,
and Prepared.new's output and possible changes to g. -/
def preparePackedView {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (v : verifier.View) : Result (core.result.Result verifier.Prepared verifier.Error ×
      Array aspis_core.field.wide_exact.WideExact 29#usize) := do
  let r5 ←
    aspis_r1_cost_probe.r1_semantic.verify_unobserved
      inst «public» v.semantic hash
  let r6 ←
    core.result.Result.map_err
      (aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError
      inst) r5 ()
  let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
  match cf4 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note hook
      aspis_r1_cost_probe.verifier.Phase.Semantic
    aspis_r1_cost_probe.verifier.Prepared.new
      inst val2 v hash g
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r7 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame
        aspis_r1_cost_probe.verifier.Error) residual
    .ok (r7, g)

/-- Executable buffer expansion / View stage. This is not the stronger
packedBufferedParsePath predicate: header and scan run in the caller, while
Prefix.parse runs inside the continuation. -/
def preparePackedBufferRun (proof : Slice U8)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (val : alloc.vec.Vec U8)
    (next : verifier.View → Result (core.result.Result verifier.Prepared verifier.Error ×
      Array aspis_core.field.wide_exact.WideExact 29#usize)) : Result (core.result.Result verifier.Prepared verifier.Error ×
      Array aspis_core.field.wide_exact.WideExact 29#usize) := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
  let ((semantic, y1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut s 13831#usize
  let i3 ← aspis_r1_cost_probe.compact.OFF_Y1
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) proof
      { start := aspis_r1_cost_probe.compact.OFF_SEMANTIC, «end» := i3 }
  let (r2, semantic1) ←
    aspis_r1_cost_probe.compact.expand_semantic s1 semantic
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i4 ← aspis_r1_cost_probe.compact.OFF_INACTIVE
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i3, «end» := i4 }
    let (r3, y11) ← aspis_r1_cost_probe.compact.expand_values s2 y1
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s3 := split_at_mut_back (semantic1, y11)
      let val1 := deref_mut_back s3
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) val1 { «end» := 13831#usize }
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) val1 { start := 13831#usize }
      let r4 ← aspis_r1_cost_probe.verifier.candidate.wide_view proof s4 s5
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue v =>
        next v
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame
            aspis_r1_cost_probe.verifier.Error) residual
        .ok (r5, g)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_r1_cost_probe.verifier.Prepared
          aspis_r1_cost_probe.verifier.Error.Insts.CoreConvertFromCodecError
          residual
      .ok (r4, g)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        aspis_r1_cost_probe.verifier.Prepared
        aspis_r1_cost_probe.verifier.Error.Insts.CoreConvertFromCodecError
        residual
    .ok (r3, g)

theorem prepare_packed_stages {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.candidate.one_tx.prepare_packed inst «public» proof hash hook g =
      (do
        let r ← aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8
        match r with
        | .Ok scratch => preparePackedBufferRun proof g scratch (preparePackedView inst «public» hash hook g)
        | .Err _ => .ok (.Err verifier.Error.Allocation,g)) := by
  rw [prepare_packed_factor]
  rfl

#print axioms prepare_packed_stages
end
end AspisRefine.Parser
