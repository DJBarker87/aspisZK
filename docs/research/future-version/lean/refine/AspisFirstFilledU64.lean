import AspisFirstHeap

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Initialized contents of the actual u64 allocation, only on successful
returns. The concrete std u64 clone instance is evaluated, not assumed. -/
theorem first_heap_filled_u64
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (n : Usize) (value : U64) (out : alloc.vec.Vec U64)
    (h : aspis_core.r0.heap.filled core.marker.CopyU64 n value = Result.ok (.Ok out)) :
    out.val = List.replicate n.val value := by
  unfold aspis_core.r0.heap.filled at h
  obtain ⟨⟨r,v⟩,hr,h⟩ := (first_bind_return _ _ _).mp h
  have hv := reserve alloc.alloc.Global (alloc.vec.Vec.new U64) n r v hr
  subst v
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    simp! only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    simp [alloc.vec.Vec.resize,alloc.vec.Vec.new,core.marker.CopyU64] at h
    subst out
    simp [List.resize]

#print axioms first_heap_filled_u64
end AspisRefine
