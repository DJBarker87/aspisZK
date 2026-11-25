import StdRangeRow
namespace I2
open Aeneas Aeneas.Std Result ProverAspis

/-- DRAFT: reserve may fail; successful reserve preserves the value list exactly.
No capacity statement and no assumption about any hidden execution state. -/
def StdVecReserveContents
    (reserve : {T : Type} → Type → alloc.vec.Vec T → Usize → Result (alloc.vec.Vec T) :=
      @alloc.vec.Vec.reserve) : Prop :=
  ∀ (T A : Type) (v v' : alloc.vec.Vec T) (n : Usize),
    reserve A v n = ok v' → v'.val = v.val

def vecReserveModel {T : Type} (_ : Type) (v : alloc.vec.Vec T) (_ : Usize) :
    Result (alloc.vec.Vec T) := ok v

theorem stdVecReserveContents_model : StdVecReserveContents @vecReserveModel := by
  intro T A v v' n h
  change ok v = ok v' at h
  cases Result.ok_injective h
  rfl

#print axioms stdVecReserveContents_model
end I2
