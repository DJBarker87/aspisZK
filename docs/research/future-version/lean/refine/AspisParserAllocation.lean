import AspisParserPackedPath
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
noncomputable section

theorem logical_y1_bytes : compact.LOGICAL_Y1=.ok 928#usize := by
  unfold compact.LOGICAL_Y1
  exact usize_mul_result 29#usize 32#usize 928#usize (by decide)

/-- Exact source behaviour at the allocation boundary: rejection is propagated
before any proof-byte read or parser call inside prepare_packed. This theorem
assumes an observed allocation result, not a contract that allocation succeeds. -/
theorem prepare_packed_allocation_reject {H : Type}
    (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (e : aspis_core.r0.Error)
    (ha : aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8=.ok (.Err e)) :
    verifier.candidate.one_tx.prepare_packed inst «public» proof hash hook g=
      .ok (.Err verifier.Error.Allocation,g) := by
  unfold verifier.candidate.one_tx.prepare_packed
  rw [logical_semantic_bytes,logical_y1_bytes]
  simp only [bind_ok]
  rw [usize_wrapping_add_eq 13831#usize 928#usize 14759#usize (by decide)]
  simp only [lift,bind_ok,ha]
  simp [core.result.Result.map_err,
    verifier.candidate.one_tx.prepare_packed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
    verifier.candidate.one_tx.prepare_packed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

#print axioms logical_y1_bytes
#print axioms prepare_packed_allocation_reject
end
end AspisRefine.Parser
