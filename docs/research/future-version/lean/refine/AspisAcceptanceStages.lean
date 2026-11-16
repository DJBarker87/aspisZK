import AspisParserPrepareComposition

/-! Whole-domain control-flow cuts of the pinned verifier. These definitions
copy only control flow; arithmetic and cryptographic helpers stay opaque. -/
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
noncomputable section

/-- Literal continuation at cf8; all subsequent rejection and abort paths remain executable. -/
def joinMerkle {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (val : verifier.Prepared) :
    Result (core.result.Result Unit verifier.Error) := do
  aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note
    hook aspis_r1_cost_probe.verifier.Phase.Final
  let i3 ← aspis_r1_cost_probe.compact.OFF_FOLDED_ROOT
  let i4 ← aspis_r1_cost_probe.compact.OFF_ROUND1
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      proof { start := i3, «end» := i4 }
  let r9 ←
    core.array.TryFromArrayCopySlice.try_from 32#usize
      core.marker.CopyU8 s1
  let folded_root ←
    core.result.Result.unwrap
      core.fmt.DebugTryFromSliceError r9
  let r10 ←
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_merkle
      inst proof val folded_root
      hash
  let cf9 ←
    core.result.Result.Insts.CoreOpsTry.branch r10
  match cf9 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note
      hook (aspis_r1_cost_probe.verifier.Phase.Merkle
      0#usize)
    .ok (core.result.Result.Ok ())
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame
      aspis_r1_cost_probe.verifier.Error) residual

/-- Literal continuation at cf7; all subsequent rejection and abort paths remain executable. -/
def joinFinal {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (val : verifier.Prepared)
    (val1 : verifier.QueryGeometry)
    (val2 : verifier.candidate.one_tx.FoldSums)
    (v : verifier.View)
    (val4 : aspis_core.field.wide_exact.WideExact) :
    Result (core.result.Result Unit verifier.Error) := do
  aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note
    hook (aspis_r1_cost_probe.verifier.Phase.QueryPart
    5#usize 0#u8)
  let i2 ←
    aspis_r1_cost_probe.verifier.candidate.one_tx.format.OFF_CERTIFICATE
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      proof { start := i2 }
  let r8 ←
    aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
      inst val v.final_message val4
      val2.rhs2 val1 s hash hook
  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
  match cf8 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    joinMerkle inst «public» proof hash hook val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame
      aspis_r1_cost_probe.verifier.Error) residual

/-- Literal continuation at cf6; all subsequent rejection and abort paths remain executable. -/
def joinRelation1 {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (val : verifier.Prepared)
    (val1 : verifier.QueryGeometry)
    (val2 : verifier.candidate.one_tx.FoldSums)
    (v : verifier.View)
    (val3 : aspis_core.field.wide_exact.WideExact) :
    Result (core.result.Result Unit verifier.Error) := do
  let we1 ← Array.index_usize val.alpha 1#usize
  let r7 ←
    aspis_r1_cost_probe.verifier.finish_relation_round
      v.round1 we1 val3 1#usize
  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
  match cf7 with
  | core.ops.control_flow.ControlFlow.Continue val4 =>
    joinFinal inst «public» proof hash hook val val1 val2 v val4
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame
      aspis_r1_cost_probe.verifier.Error) residual

/-- Literal continuation at cf5; all subsequent rejection and abort paths remain executable. -/
def joinRelation0 {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (val : verifier.Prepared)
    (val1 : verifier.QueryGeometry)
    (val2 : verifier.candidate.one_tx.FoldSums)
    (v : verifier.View) :
    Result (core.result.Result Unit verifier.Error) := do
  let we ← Array.index_usize val.alpha 0#usize
  let r6 ←
    aspis_r1_cost_probe.verifier.finish_relation_round
      v.round0 we val.claim 0#usize
  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
  match cf6 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    joinRelation1 inst «public» proof hash hook val val1 val2 v val3
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame
      aspis_r1_cost_probe.verifier.Error) residual

/-- Literal continuation at cf4; all subsequent rejection and abort paths remain executable. -/
def joinFoldTest {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (val : verifier.Prepared)
    (val1 : verifier.QueryGeometry)
    (val2 : verifier.candidate.one_tx.FoldSums) :
    Result (core.result.Result Unit verifier.Error) := do
  let b ←
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
      val2.lhs1 val2.rhs1
  if b
  then
    .ok (core.result.Result.Err
      aspis_r1_cost_probe.verifier.Error.Query)
  else
    let r5 ←
      aspis_r1_cost_probe.verifier.candidate.one_tx.relation_view
        proof
    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf5 with
    | core.ops.control_flow.ControlFlow.Continue v =>
      joinRelation0 inst «public» proof hash hook val val1 val2 v
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame
        aspis_r1_cost_probe.verifier.Error) residual

/-- Literal continuation at cf3; all subsequent rejection and abort paths remain executable. -/
def joinFolds {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g1 : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (val : verifier.Prepared)
    (val1 : verifier.QueryGeometry) :
    Result (core.result.Result Unit verifier.Error) := do
  let i ← aspis_r1_cost_probe.compact.OFF_OPENINGS
  let i1 ← aspis_r1_cost_probe.compact.OFF_NODES
  let openings ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
      { start := i, «end» := i1 }
  let r4 ←
    aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums openings
      val.queries val.rho val.alpha g1 val1 hook
  let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
  match cf4 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    joinFoldTest inst «public» proof hash hook val val1 val2
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
      residual

/-- Literal continuation at cf2; all subsequent rejection and abort paths remain executable. -/
def joinGeometry {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g1 : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (val : verifier.Prepared) :
    Result (core.result.Result Unit verifier.Error) := do
  aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note hook
    aspis_r1_cost_probe.verifier.Phase.Prepare
  let r3 ←
    aspis_r1_cost_probe.verifier.QueryGeometry.for_range val.queries
      0#usize aspis_r1_cost_probe.compact.QUERIES
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    joinFolds inst «public» proof hash hook g1 val val1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
      residual

/-- Literal continuation at cf1; all subsequent rejection and abort paths remain executable. -/
def joinPrepare {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook) :
    Result (core.result.Result Unit verifier.Error) := do
  aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note hook
    aspis_r1_cost_probe.verifier.Phase.Parsed
  let g := Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO
  let (r2, g1) ←
    aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed
      inst «public» proof hash hook g
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val =>
    joinGeometry inst «public» proof hash hook g1 val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
      residual

/-- Literal continuation at cf; all subsequent rejection and abort paths remain executable. -/
def joinScan {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook) :
    Result (core.result.Result Unit verifier.Error) := do
  let r1 ← aspis_r1_cost_probe.verifier.candidate.canonical_scan proof
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    joinPrepare inst «public» proof hash hook
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
      residual

/-- Header followed by the named source-order continuations. -/
def verifyHookedStages {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook) :
    Result (core.result.Result Unit verifier.Error) := do
  let r ←
    aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape proof
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    joinScan inst «public» proof hash hook
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual

/-- Exact whole-domain equality, including every early return and outer abort.
This is control-flow factorisation, not a source-to-model acceptance theorem. -/
theorem verify_hooked_stages {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook) :
    verifier.candidate.one_tx.verify_hooked inst «public» proof hash hook =
      verifyHookedStages inst «public» proof hash hook := by
  simp only [verifier.candidate.one_tx.verify_hooked, verifyHookedStages,
    joinScan, joinPrepare, joinGeometry, joinFolds, joinFoldTest,
    joinRelation0, joinRelation1, joinFinal, joinMerkle]
  with_unfolding_all rfl

/-- The prepare cut expands through the already proved allocated/buffered
stage and retains the actual semantic verifier and Prepared.new. -/
theorem join_prepare_stages {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook) :
    joinPrepare inst «public» proof hash hook =
      (do
        verifier.candidate.one_tx.Hook.note hook verifier.Phase.Parsed
        let g := Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO
        let (r2, g1) ← (do
          let r ← aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8
          match r with
          | .Ok scratch =>
            preparePackedBufferRun proof g scratch (preparePackedView inst «public» hash hook g)
          | .Err _ => .ok (.Err verifier.Error.Allocation,g))
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | .Continue val => joinGeometry inst «public» proof hash hook g1 val
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame verifier.Error) residual) := by
  simp only [joinPrepare, prepare_packed_stages]
  with_unfolding_all rfl

#print axioms verify_hooked_stages
#print axioms join_prepare_stages
end
end AspisRefine.Parser
