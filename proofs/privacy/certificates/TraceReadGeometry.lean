import TraceReadsModelImports
import R0P.SemHonest

/-! Boolean selector adapter for the imported R0P definitions. -/
noncomputable section
namespace PTOP.TraceReadGeometry
open ProtocolRecords EarlyRows LateRows SpecAttempt TypedSpec LinkModel TraceModel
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
end PTOP.TraceReadGeometry
