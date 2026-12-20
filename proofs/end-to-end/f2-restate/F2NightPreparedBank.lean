import F2NightPreparedPasses

/-! Meter both charges in the same ordered close bank. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open scoped BigOperators

def preparedCloseBank (build : NumeratorBuilder) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) (roots : RootBank) : CloseBank × Nat × Nat :=
  let lanes := fun lane => preparedEvalCloseLane build charge (W lane) ((rootLane roots lane).1.getD [])
  (⟨Array.ofFn (fun lane => (lanes lane).1), Array.size_ofFn⟩,
    ∑ lane : Fin 29, (lanes lane).2.1, ∑ lane : Fin 29, (lanes lane).2.2)

attribute [local irreducible] preparedEvalCloseLane rootLane fullNumeratorLane fieldCloseLane

theorem preparedCloseBank_projections (build : NumeratorBuilder)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (charge : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) (roots : RootBank) :
    ((preparedCloseBank build charge W roots).1, (preparedCloseBank build charge W roots).2.1) =
      fullNumeratorBank build W roots ∧
    ((preparedCloseBank build charge W roots).1, (preparedCloseBank build charge W roots).2.2) =
      packFieldCloseBank charge W roots := by
  have hp (lane : Fin 29) := (preparedEvalCloseLane_projections build hv charge
    (W lane) ((rootLane roots lane).1.getD [])).1
  have he (lane : Fin 29) := (preparedEvalCloseLane_projections build hv charge
    (W lane) ((rootLane roots lane).1.getD [])).2
  constructor
  · simp only [preparedCloseBank, fullNumeratorBank, ← hp]
  · simp only [preparedCloseBank, packFieldCloseBank, ← he]

#print axioms preparedCloseBank_projections

end AspisE2E.F2Night
