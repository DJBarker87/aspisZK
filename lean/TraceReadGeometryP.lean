import TraceReadsModelImportsP
import R0P.SemHonest
/- Pass 36 pivot port of lean/TraceReadGeometry.lean (sha256 fe81137381e365e7): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Boolean selector adapter for the imported R0P definitions. -/
noncomputable section
namespace PTOP.TraceReadGeometryP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F : Type} [Field F]

theorem point_coordinates (r : TraceRows) :
    (fun i : Fin 10 => (MaskValidity2.point r : List F).getD i.val 0) = R0P.Sumcheck.ofBool r := by
  funext i
  simp only [MaskValidity2.point,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [R0P.Sumcheck.ofBool,i.isLt]

theorem row_physical (b : Fin 1024) : R0P.rowOf (physicalRow b)=b :=
  R0P.SemSource.rowOf_rowBits b

theorem selector_point (b : Fin 1024) :
    R0P.SemSource.selAt (fun i => (MaskValidity2.point (physicalRow b) : List F).getD i.val 0) =
      R0P.rowSel b := by
  rw [point_coordinates,R0P.SemSource.selAt_ofBool,row_physical]

#print axioms point_coordinates
#print axioms row_physical
#print axioms selector_point
end PTOP.TraceReadGeometryP
