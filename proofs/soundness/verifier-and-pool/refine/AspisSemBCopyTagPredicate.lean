import AspisSemBCopyTagConstants
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- Literal finite registry proposition, proved below in bounded chunks. -/
def SemBTagRegistryAt (i : Fin 272) : Prop :=
  (arrayAt COPY_TAG_TERMS.1 ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBTagHigh i).val ∧
    (arrayAt COPY_TAG_TERMS.2 ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBNativeLink (semBTagLink i)).tag.val ∧
    (semBTagHigh i).val=(semBNativeEndpoint (semBTagLink i) (semBTagSide i)).row.val/16 ∧
    semBTagCoordinate i=semBEndpointGroup (semBTagLink i) (semBTagSide i) ∧
    semBTagOffset ⟨(semBTagCoordinate i).val,by have := (semBTagCoordinate i).isLt; omega⟩ ≤ i.val ∧
    i.val<semBTagOffset ⟨(semBTagCoordinate i).val+1,by have := (semBTagCoordinate i).isLt; omega⟩
end AspisRefine.Semantic
