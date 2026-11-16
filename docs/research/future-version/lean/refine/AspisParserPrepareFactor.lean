import AspisParserAllocation
import AspisParserBufferedPath
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
noncomputable section

/-- Literal continuation after the first allocation of prepare_packed.
No header/scan or parser-success predicate is inserted. In particular, the
semantic verification and Prepared.new calls remain executable code. -/
def preparePackedAllocated {H : Type}
    (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (val : alloc.vec.Vec U8) :
    Result (core.result.Result verifier.Prepared verifier.Error ×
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

/-- Whole-domain literal allocation factorisation. Outer Aeneas aborts/divergence
propagate through bind; every inner allocation error becomes Allocation with
unchanged g. This assumes neither allocation success nor an allocator contract. -/
theorem prepare_packed_factor {H : Type}
    (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.candidate.one_tx.prepare_packed inst «public» proof hash hook g =
      (do
        let r ← aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8
        match r with
        | .Ok scratch => preparePackedAllocated inst «public» proof hash hook g scratch
        | .Err _ => .ok (.Err verifier.Error.Allocation,g)) := by
  unfold verifier.candidate.one_tx.prepare_packed
  rw [logical_semantic_bytes,logical_y1_bytes]
  simp only [bind_ok]
  rw [usize_wrapping_add_eq 13831#usize 928#usize 14759#usize (by decide)]
  simp only [lift,bind_ok]
  generalize aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8 = allocation
  apply congrArg (fun k => allocation >>= k)
  funext r
  cases r <;>
      simp [lift,bind_ok,core.result.Result.map_err,
        verifier.candidate.one_tx.prepare_packed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
        verifier.candidate.one_tx.prepare_packed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,preparePackedAllocated] <;> rfl

#print axioms prepare_packed_factor
end
end AspisRefine.Parser
