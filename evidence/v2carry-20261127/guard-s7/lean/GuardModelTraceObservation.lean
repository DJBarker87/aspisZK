import GuardModelTraceLayout
import GuardBridgeTracePhysical
import GuardBridgeTraceDecode

/-! T3 coordinate core on the existing M31 observation; sparse source
balancing is transported algebraically, never by a row-table reduction. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.EarlyRows
open PTOP.GuardBridgeTraceCoordinates PTOP.GuardBridgeTraceObservation
open PTOP.GuardSufficiencyOwnCoordinates PTOP.GuardSufficiencyOwnLane
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

 theorem flat_own_first {Ch : Type} (c : Public Ch) (C : Column QM31 10) (p : Fin 6) :
    flat (own c C) ⟨p.val,by omega⟩ = (observation qmBaseRead c C).1 p := by
  fin_cases p <;> simp [flat,own,observation,PTOP.EarlyRows.mleL]

 theorem trace_own_coordinates {Ch : Type} (c : Public Ch) (C : Column QM31 10) :
    traceCoordinates qmCoordinates qmBaseRead (own c C)=
      coordinates qmCoordinates (modelObservation c C) := by
  rw [model_observation_is_own]
  funext r
  change encode qmCoordinates qmBaseRead (flat (own c C)) r =
    pack qmCoordinates (observation qmBaseRead c C) r
  by_cases hr : r.val<24
  · simp only [encode,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dif_pos hr,pack]
    rw [flat_own_first c C ⟨r.val/4,by omega⟩]
  · have h0 : ¬r.val-18<3 := by omega
    have h1 : r.val-18≠3 := by omega
    have h2 : ¬r.val-18<6 := by omega
    have hd : (r.val-18-6)/4=(r.val-24)/4 := by omega
    have hm : (r.val-18-6)%4=(r.val-24)%4 := by omega
    simp only [encode,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dif_neg hr,pack,
      flat,dif_neg h0,if_neg h1,dif_neg h2,hd,hm]
    rfl

 def modelTraceDraw {Ch : Type} (c : Public Ch) (i : Fin 16) (u : Fin 1024 → M31) :=
  traceSource (physicalRow 0) c qmBase (PTOP.TraceModelP.elig (physicalRow 0) c) i
    (fun r => PTOP.GuardBridgeTraceBaseField.scalarLift P qmBase
      (u (PTOP.GuardBridgeTraceRowEquiv.physEquiv.symm r)))

 theorem residue_observation_eq {Ch : Type} (c : Public Ch) :
    PTOP.GuardBridgeTraceResidueSource.observation c qmCoordinates qmBaseRead =
      modelObservedBase c := by
  apply LinearMap.ext
  intro v
  exact trace_own_coordinates c (embedBaseColumn v)

 theorem residue_raw_eq {Ch : Type} (c : Public Ch) :
    PTOP.GuardBridgeTracePhysical.rawOf
      (PTOP.GuardBridgeTraceResidueSource.observation c qmCoordinates qmBaseRead)
      PTOP.GuardBridgeTraceRowEquiv.physEquiv = raw c := by
  funext r
  rw [PTOP.GuardBridgeTracePhysical.rawOf,residue_observation_eq]
  exact model_observation_raw c r

#print axioms flat_own_first
#print axioms trace_own_coordinates
#print axioms residue_observation_eq
#print axioms residue_raw_eq
end PTOP.GuardModel
