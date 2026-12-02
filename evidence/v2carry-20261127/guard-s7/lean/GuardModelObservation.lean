import GuardModelDefs
import GuardModelBaseCoordinates
import GuardSufficiencyOwnCoordinates

/-! Common 112-coordinate observation from the specification functionals.
Its raw columns are identified with the authored model, before any source
balancing or source-section construction. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows PTOP.ProtocolRecords
open PTOP.GuardSufficiencyOwnLane PTOP.GuardSufficiencyOwnCoordinates
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

def modelObservation {Ch : Type} (c : Public Ch) :
    Column QM31 10 →ₗ[M31] LaneOwn M31 QM31 :=
  (LinearMap.pi fun j : Fin 6 =>
    (PTOP.LateRows.functionals c.order c.first
      (PTOP.LinkModelPivot.allInactive (physicalRow 0) c) c.alpha c.shift c.zx c.zy
      ⟨1+j.val,by omega⟩).restrictScalars M31).prod
    (LinearMap.pi fun q : Fin 22 => LinearMap.pi fun s : Fin 4 =>
      qmBaseRead.comp (((LinearMap.proj s).comp
        ((PTOP.LateRows.fibreL (c.cx q) (c.cy q)).comp
          (PTOP.LateRows.coefficient c.order).toLinearMap)).restrictScalars M31))

def embedBaseColumn : Column M31 10 →ₗ[M31] Column QM31 10 :=
  LinearMap.pi fun r => (Algebra.linearMap M31 QM31).comp (LinearMap.proj r)

theorem embedBaseColumn_unit (row : Fin 10 → Bool) :
    embedBaseColumn (Pi.single row 1) = Pi.single row 1 := by
  funext r
  by_cases hr : r = row <;> simp [embedBaseColumn,Pi.single_apply,hr]

def modelObservedBase {Ch : Type} (c : Public Ch) :
    Column M31 10 →ₗ[M31] (Fin 112 → M31) :=
  (coordinates qmCoordinates).toLinearMap.comp ((modelObservation c).comp embedBaseColumn)

theorem modelObservation_queries {Ch : Type} (c : Public Ch) (C : Column QM31 10)
    (q : Fin 22) (s : Fin 4) :
    (modelObservation c C).2 q s = qmBaseRead
      ((PTOP.LateRows.fibreL (c.cx q) (c.cy q))
        (PTOP.LateRows.coefficient c.order C) s) := by
  simp only [modelObservation,LinearMap.prod_apply,Function.prod,LinearMap.pi_apply,
    LinearMap.comp_apply,LinearMap.restrictScalars_apply,LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap,LinearEquiv.coe_coe]

theorem qmBaseRead_limb (z : QM31) : qmBaseRead z = limb z 0 := rfl

theorem model_observation_raw {Ch : Type} (c : Public Ch) (r : Fin 1024) :
    modelObservedBase c (Pi.single (physicalRow r) 1) = raw c r := by
  change pack qmCoordinates (modelObservation c (embedBaseColumn _)) = _
  rw [embedBaseColumn_unit]
  funext k
  by_cases hk : k.val < 24
  · simp only [pack,raw,dite_eq_left hk]
    rfl
  · simp only [pack,raw,dite_eq_right hk,modelObservation_queries,qmBaseRead_limb]

#print axioms embedBaseColumn_unit
#print axioms model_observation_raw
end PTOP.GuardModel
