import GuardModelObservation
import GuardModelFunctionalCore
import GuardModelBalanceCore
import GuardSufficiencyMLaneSource

/-! Join the packed model observation to the actual common M-own observation.
No native routine is attached and no observation-entry equation is assumed. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows PTOP.ProtocolRecords
open PTOP.GuardSufficiencyOwnLane PTOP.GuardSufficiencyOwnCoordinates
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

theorem model_observation_is_own {Ch : Type} (c : Public Ch) (C : Column QM31 10) :
    modelObservation c C = observation qmBaseRead c C := by
  have hextra : PTOP.LateRows.extraCoefficients c.order c.first =
      PTOP.LateRowsPivot.extraCoefficients (F:=QM31) c.order c.first := by
    apply LinearMap.ext
    intro D
    exact extraCoefficients_pivot_eq c.order c.first D
  apply Prod.ext
  · funext j
    fin_cases j <;>
      simp [modelObservation,LinearMap.prod_apply,Function.prod,
        PTOP.LateRows.functionals,observation,hextra,PTOP.EarlyRows.mleL,
        coefficient_pivot_eq,circle_pivot_eq (r:=256)]
  · funext q s
    rw [modelObservation_queries,fibre_pivot_eq (r:=256),coefficient_pivot_eq]
    rfl

#print axioms model_observation_is_own
end PTOP.GuardModel
