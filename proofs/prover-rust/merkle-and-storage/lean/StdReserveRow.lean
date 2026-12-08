import StdRangeRow
namespace I2
open Aeneas Aeneas.Std Result ProverAspis

/-- Adopted contents contract for `alloc::vec::Vec::try_reserve_exact` (definitionally equal
to `PTOP.R2L.C.StdVecTryReserveExactContents`): preserves the value list on return. -/
def StdVecTryReserveExactContents
    (tryReserve : {T : Type} → Type → alloc.vec.Vec T → Usize →
      Result (core.result.Result Unit alloc.collections.TryReserveError × alloc.vec.Vec T) :=
      @alloc.vec.Vec.try_reserve_exact) : Prop :=
  ∀ (T A : Type) (v v' : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit alloc.collections.TryReserveError),
    tryReserve A v n = ok (r, v') → v'.val = v.val

def vecTryReserveExactModel {T : Type} (_ : Type) (v : alloc.vec.Vec T) (_ : Usize) :
    Result (core.result.Result Unit alloc.collections.TryReserveError × alloc.vec.Vec T) :=
  ok (.Ok (), v)

theorem stdVecTryReserveExactContents_model :
    StdVecTryReserveExactContents @vecTryReserveExactModel := by
  intro T A v v' n r h
  change ok (.Ok (), v) = ok (r, v') at h
  have h' := Result.ok_injective h
  cases (Prod.mk.inj h').2
  rfl

#print axioms stdVecTryReserveExactContents_model
end I2
