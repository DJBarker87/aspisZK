import GuardModelTraceObservation
import GuardBridgeTracePaddingSource

/-! T4: actual selected padding source and independent lane product. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.EarlyRows
open PTOP.GuardBridgeTraceCoordinates PTOP.GuardBridgeTraceObservation
open PTOP.GuardBridgeTracePaddingSource PTOP.GuardBridgeTraceDecode
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

 theorem ownK_decode {Ch : Type} (c : Public Ch) (r : Fin 1024) :
    ownK c r=decode qmCoordinates (balancedRaw c 0 r) := by
  funext j
  by_cases hj : j.val<6
  · simp only [ownK,decode,dif_pos hj]
    rfl
  · simp only [ownK,decode,dif_neg hj]

 theorem model_padding_entries {Ch : Type} (c : Public Ch)
    (GeometryBase : PTOP.TypedSpecPivot.geoBase qmBase c)
    (RowsInactive : ∀ j, inactive c (paddingRows j)) (j : Fin 94) :
    paddingEvaluation c (physicalRow 0) (fun j => physicalRow (paddingRows j))
      (Pi.single j 1) = (matricesFixed c).padding j := by
  rw [padding_evaluation_unit]
  change _=ownK c (paddingRows j)
  rw [ownK_decode]
  change _=decode qmCoordinates (PTOP.GuardSufficiencyOwn.balancedColumn
    (raw c) {r | inactive c r} 0 (paddingRows j))
  rw [←residue_raw_eq c]
  exact (decode_balanced qmBase c qmCoordinates qmBaseRead qmBaseRead_recover GeometryBase
    PTOP.GuardBridgeTraceRowEquiv.physEquiv {r | inactive c r} 0 (paddingRows j)
    (RowsInactive j)).symm

 theorem model_bSource_product {Ch : Type} (c : Public Ch)
    (bs : Fin 17 → PTOP.LinkModelPivot.BIndependent (physicalRow 0) c qmBase
      (PTOP.TraceModelP.elig (physicalRow 0) c)) :
    ∃ b, ∀ i, PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) c qmBase
      (PTOP.TraceModelP.elig (physicalRow 0) c) (PTOP.TraceModelP.depR (physicalRow 0) c)
      b (uLane i)=
    PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) c qmBase
      (PTOP.TraceModelP.elig (physicalRow 0) c) (PTOP.TraceModelP.depR (physicalRow 0) c)
      (bs i) (uLane i) := by
  refine ⟨(fun l => (bs ⟨l.val,by omega⟩).1 l,(bs 16).2),?_⟩
  intro i
  by_cases hi : i.val<16
  · let l : Fin 16 := ⟨i.val,hi⟩
    have he : (⟨l.val,by omega⟩ : Fin 17)=i := Fin.ext rfl
    rw [←he,PTOP.ConcreteSources2Pivot.trace_eq,PTOP.ConcreteSources2Pivot.trace_eq]
  · have he : i=16 := Fin.ext (by omega)
    subst i
    change PTOP.ConcreteSources2Pivot.bSource2 _ _ _ _ _ _ 26=
      PTOP.ConcreteSources2Pivot.bSource2 _ _ _ _ _ (bs 16) 26
    rw [PTOP.ConcreteSources2Pivot.padding_eq,PTOP.ConcreteSources2Pivot.padding_eq]

#print axioms ownK_decode
#print axioms model_padding_entries
#print axioms model_bSource_product
end PTOP.GuardModel
