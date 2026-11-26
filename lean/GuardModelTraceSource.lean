import GuardModelTraceRank
import GuardModelTraceObservation

/-! T3 actual typed source coordinates and injectivity. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.EarlyRows
open PTOP.GuardBridgeTraceCoordinates PTOP.GuardBridgeTracePhysical
open PTOP.GuardBridgeTraceRowEquiv PTOP.GuardBridgeTraceResidueSource
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

 theorem model_trace_rows {Ch : Type} (c : Public Ch)
    (LastInactive : inactive c 1023) (i : Fin 16) :
    eligibleRowsOf physEquiv (PTOP.TraceModelP.elig (physicalRow 0) c i)=
      (eligibleRows i).toFinset := by
  ext r
  simp only [eligibleRowsOf,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]
  exact physical_trace_eligible c LastInactive i r

 theorem model_trace_dep {Ch : Type} (c : Public Ch)
    (LastInactive : inactive c 1023) (i : Fin 16) :
    physEquiv.symm (PTOP.TraceModelP.depR (physicalRow 0) c i)=1023 := by
  rw [PTOP.TraceModelP.depR_eq_last (physicalRow 0) c ⟨LastInactive⟩]
  exact physEquiv.symm_apply_apply 1023

 theorem model_trace_coordinates {Ch : Type} (c : Public Ch)
    (PivotExcluded : physicalRow 0∉c.inactive) (LastInactive : inactive c 1023)
    (i : Fin 16) (u : Fin 1024 → M31) :
    traceCoordinates qmCoordinates qmBaseRead
      (PTOP.TypedGuardBridgePivot.laneU
        (PTOP.SpecAttemptPivot.sU (physicalRow 0) c
          (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) c qmBase
            (PTOP.TraceModelP.elig (physicalRow 0) c) (PTOP.TraceModelP.depR (physicalRow 0) c)
            (modelTraceDraw c i u))) ⟨i.val,by omega⟩) =
      PTOP.GuardBridgeTraceRaw.eligibleMap (raw c) {r | inactive c r} 1023
        (eligibleRows i).toFinset u := by
  change traceCoordinates qmCoordinates qmBaseRead
    (PTOP.TypedGuardBridgePivot.laneU (PTOP.SpecAttemptPivot.sU _ c
      (PTOP.ConcreteSources2Pivot.bSource2 _ c qmBase _ _
        (source P _ c qmBase _ i (fun r => u (physEquiv.symm r))))) _) = _
  rw [source_coordinates P _ c qmBase qmCoordinates qmBaseRead PivotExcluded]
  rw [←PTOP.GuardBridgeTraceTranspose.observation_transpose _ _ _
    (PTOP.TraceModelP.dep_in_inactive (physicalRow 0) c i)]
  rw [transpose_physical]
  rw [residue_raw_eq,model_trace_dep c LastInactive,model_trace_rows c LastInactive]
  rfl
  all_goals exact PTOP.TraceModelP.dep_in_inactive (physicalRow 0) c i

 theorem model_trace_injective {Ch : Type} (c : Public Ch)
    (GeometryBase : PTOP.TypedSpecPivot.geoBase qmBase c) :
    ∀ i : Fin 16, Set.InjOn (traceCoordinates qmCoordinates qmBaseRead)
      (Set.range (fun C : PTOP.TypedSpecPivot.typedColumns (n:=10) qmBase =>
        PTOP.TypedGuardBridgePivot.laneU
          (PTOP.SpecAttemptPivot.sU (physicalRow 0) c C) ⟨i.val,by omega⟩)) :=
  trace_coordinate_injective (physicalRow 0) qmBase c qmCoordinates qmBaseRead
    qmBaseRead_recover GeometryBase

#print axioms model_trace_rows
#print axioms model_trace_dep
#print axioms model_trace_coordinates
#print axioms model_trace_injective
end PTOP.GuardModel
