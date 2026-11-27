import AspisSecondCoefficientsLoop

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Success of a monadic bind exposes the actual predecessor return. -/
theorem second_bind_eq_ok_iff {α β : Type} (m : Result α) (f : α → Result β) (y : β) :
    Aeneas.Std.bind m f = .ok y ↔ ∃ x, m = .ok x ∧ f x = .ok y := by
  cases h : m <;> simp

/-- Successful emitted allocation/resize has the requested length. This does
not assert that opaque allocation succeeds. The clone premise is the actual
clone identity of the element type. -/
theorem second_filled_length {T : Type} (inst : core.marker.Copy T)
    (clone : ∀ x, inst.cloneInst.clone x = .ok x) (n : Usize) (value : T)
    (v : alloc.vec.Vec T) (ha : aspis_core.r0.heap.filled inst n value = .ok (.Ok v)) :
    v.val.length = n.val := by
  unfold aspis_core.r0.heap.filled at ha
  rw [second_bind_eq_ok_iff] at ha
  obtain ⟨⟨r,out⟩,hr,ha⟩ := ha
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at ha
  | Ok u =>
    obtain ⟨v',hv,hval⟩ := Final.result_of_spec _ _
      (alloc.vec.Vec.resize_spec inst.cloneInst out n value (clone value))
    simp [core.result.Result.map_err,
      aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError,
      core.result.Result.Insts.CoreOpsTry.branch,hv] at ha
    subst v
    rw [hval,List.resize_length]

#print axioms second_bind_eq_ok_iff
#print axioms second_filled_length
end AspisRefine
