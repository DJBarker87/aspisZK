import contracts.AllocatorABICompilerSourceToELF_tryReserveExact

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

theorem first_bind_return {α β : Type} (m : Result α) (f : α → Result β) (y : β) :
    Aeneas.Std.bind m f = .ok y ↔ ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m <;> simp

/-- Accepted-run heap initialization. No allocation success is assumed.
The only external contract says reservation preserves initialized contents. -/
theorem first_heap_filled_length
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    {T : Type} (inst : core.marker.Copy T) (n : Usize) (value : T)
    (out : alloc.vec.Vec T)
    (h : aspis_core.r0.heap.filled inst n value = Result.ok (.Ok out)) :
    out.val.length = n.val := by
  unfold aspis_core.r0.heap.filled at h
  obtain ⟨⟨r,v⟩,hr,h⟩ := (first_bind_return _ _ _).mp h
  have hv := reserve alloc.alloc.Global (alloc.vec.Vec.new T) n r v hr
  subst v
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    simp! only [bind_ok,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch] at h
    unfold alloc.vec.Vec.resize at h
    split at h
    · simp only [bind_ok,Result.ok.injEq,core.result.Result.Ok.injEq] at h
      subst out
      simp
    · obtain ⟨val,hc,h⟩ := (first_bind_return _ _ _).mp h
      simp only [bind_ok,Result.ok.injEq,core.result.Result.Ok.injEq] at h
      subst out
      obtain ⟨value1,hclone,hv⟩ := (first_bind_return _ _ _).mp hc
      simp only [Result.ok.injEq] at hv
      subst val
      simp

#print axioms first_bind_return

#print axioms first_heap_filled_length
end AspisRefine
