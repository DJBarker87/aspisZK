import GuardModelTraceSource
import GuardModelTracePadding
import GuardSufficiencyTrace

/-! T5: actual trace bridge. LastInactive is a named layout condition,
not a change to ModelTargetFixed. No NonDegenerate is used. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows
open PTOP.GuardBridgeTraceRaw PTOP.GuardBridgeTraceCoordinates
open PTOP.GuardBridgeTracePaddingSource
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

 theorem model_trace_onto {Ch : Type} (c : Public Ch)
    (PivotExcluded : physicalRow 0∉c.inactive)
    (LastInactive : inactive c 1023)
    (GeometryBase : PTOP.TypedSpecPivot.geoBase qmBase c)
    (passedTrace : traceGuard c) (passedGuard4 : guard4Fixed c) :
    Function.Surjective (PTOP.TypedSpecPivot.sMT (physicalRow 0) qmBase
      (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) c qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) c) (PTOP.TraceModelP.depR (physicalRow 0) c)) c
      (PTOP.ConcreteSources2Pivot.bTyped (physicalRow 0) c qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) c) (PTOP.TraceModelP.depR (physicalRow 0) c))) := by
  have rowsInactive (j : Fin 94) : inactive c (paddingRows j) := by
    have h := (passedGuard4.2.1.1 j).2
    change decide (inactive c (paddingRows j))=true at h
    exact of_decide_eq_true h
  exact PTOP.GuardSufficiencyTrace.typed_M_onto_from_coupled_search
    (physicalRow 0) qmBase
    (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) c qmBase
      (PTOP.TraceModelP.elig (physicalRow 0) c) (PTOP.TraceModelP.depR (physicalRow 0) c)) c
    (PTOP.ConcreteSources2Pivot.bTyped (physicalRow 0) c qmBase
      (PTOP.TraceModelP.elig (physicalRow 0) c) (PTOP.TraceModelP.depR (physicalRow 0) c))
    (model_bSource_product c)
    (matricesFixed c) 0 (raw c) {r | inactive c r} ownRows
    (privateMap (raw c) {r | inactive c r} 1023)
    (fun i => eligibleMap (raw c) {r | inactive c r} 1023 (eligibleRows i).toFinset)
    (modelTraceDraw c) (traceCoordinates qmCoordinates qmBaseRead)
    PTOP.GuardBridgeTracePadding.paddingCoordinates
    (paddingEvaluation c (physicalRow 0) (fun j => physicalRow (paddingRows j)))
    (paddingSource (physicalRow 0) c qmBase (PTOP.TraceModelP.elig (physicalRow 0) c)
      (physicalRow 0) (fun j => physicalRow (paddingRows j)))
    (physical_zero_inactive c) LastInactive (fixed_trace_own_entries c)
    (private_range (raw c) {r | inactive c r} LastInactive)
    (fun i => eligible_containment _ _ _ _)
    (model_trace_coordinates c PivotExcluded LastInactive)
    (model_trace_injective c GeometryBase)
    (model_padding_entries c GeometryBase rowsInactive)
    (padding_coordinates (physicalRow 0) c qmBase (PTOP.TraceModelP.elig (physicalRow 0) c)
      (PTOP.TraceModelP.depR (physicalRow 0) c) (physicalRow 0)
      (fun j => physicalRow (paddingRows j)) PivotExcluded
      (physical_zero_inactive c) rowsInactive)
    (trace_guard_rank c LastInactive passedTrace) passedGuard4.2.2.1 passedGuard4.2.1

#print model_trace_onto
#print axioms model_trace_onto
end PTOP.GuardModel
