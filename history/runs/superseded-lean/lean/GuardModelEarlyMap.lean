import GuardModelBaseCoordinates
import GuardModelDefs
import GuardBridgeEarlyModelInstance2

/-! The actual canonical A-source early map, in the specified 1084-coordinate
chart. Its kernel equation is derived by coordinate injectivity; no early
coverage, source-shape, or residual-entry premise is assumed. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencyPrimeLinear
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

def modelEarlyCoordinates {Ch : Type} (c : Public Ch)
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) :=
  PTOP.GuardBridgeEarlyGeometry3.coordinates_of_geo (physicalRow 0) c AddedGeometry qmCoordinates

def modelEarlyMap {Ch : Type} (c : Public Ch)
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) :=
  additiveLinear (p:=P) ((modelEarlyCoordinates c AddedGeometry).toAddMonoidHom.comp
    (PTOP.SpecAttemptPivot.sE (physicalRow 0) (PTOP.ConcreteSources.aSource qmBase 10) c))

theorem modelEarlyMap_apply {Ch : Type} (c : Public Ch)
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c)
    (a : PTOP.ConcreteSources.A qmBase 10) :
    modelEarlyMap c AddedGeometry a = modelEarlyCoordinates c AddedGeometry
      (PTOP.SpecAttemptPivot.sE (physicalRow 0) (PTOP.ConcreteSources.aSource qmBase 10) c a) := rfl

theorem modelEarlyMap_kernel {Ch : Type} (c : Public Ch)
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c)
    (a : PTOP.ConcreteSources.A qmBase 10) :
    modelEarlyMap c AddedGeometry a = 0 ↔
      PTOP.SpecAttemptPivot.sE (physicalRow 0) (PTOP.ConcreteSources.aSource qmBase 10) c a = 0 := by
  rw [modelEarlyMap_apply]
  constructor
  · intro h
    apply (modelEarlyCoordinates c AddedGeometry).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

#print axioms modelEarlyMap_apply
#print axioms modelEarlyMap_kernel
end PTOP.GuardModel
