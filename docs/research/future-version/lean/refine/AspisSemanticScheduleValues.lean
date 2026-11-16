import AspisSemanticHighRanges
import AspisSemanticScheduleVariant
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-! Named local source formulas, retaining the compiled setup statement.
These definitions do not replace or change the protocol model. -/
def scheduleInitialValues (v : CompiledVariant)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    Fin (16#usize).val → QM31Exact :=
    let high := fun j : Fin (64#usize).val => absQM31 (arrayAt s.high j)
    let low := fun j : Fin (16#usize).val => absQM31 (arrayAt s.low j)
    let nodes := highSum s 4 21+highSum s 33 24
    let (transfer,fixed,eight,two) := R0P.scheduleVariantSelectors (absVariant v)
      (high ⟨27,by scalar_tac⟩) (high ⟨28,by scalar_tac⟩) (high ⟨29,by scalar_tac⟩)
    let full := low ⟨0,by scalar_tac⟩*((((high ⟨0,by scalar_tac⟩+high ⟨1,by scalar_tac⟩)+high ⟨25,by scalar_tac⟩)+high ⟨30,by scalar_tac⟩)+transfer+fixed)
    let rate := low ⟨0,by scalar_tac⟩*nodes
    let note := (high ⟨1,by scalar_tac⟩+high ⟨30,by scalar_tac⟩)+transfer
    let domain := (high ⟨0,by scalar_tac⟩*1095958529+note*1095958531)+high ⟨25,by scalar_tac⟩*1095958530
    let length := (high ⟨0,by scalar_tac⟩*8+note*18)+high ⟨25,by scalar_tac⟩*16
    let initial := fun j : Fin (16#usize).val =>
      (if j.val<8 then full+rate else full)*absQM31 (arrayAt o.z j)
    fun j : Fin (16#usize).val =>
      if j.val=9 then initial j-low ⟨0,by scalar_tac⟩*length
      else if j.val=8 then initial j-low ⟨0,by scalar_tac⟩*domain else initial j

def scheduleAbsorptionValues (v : CompiledVariant)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    Fin (16#usize).val → QM31Exact :=
    let high := fun j : Fin (64#usize).val => absQM31 (arrayAt s.high j)
    let low := fun j : Fin (16#usize).val => absQM31 (arrayAt s.low j)
    let nodes := highSum s 4 21+highSum s 33 24
    let (transfer,fixed,eight,two) := R0P.scheduleVariantSelectors (absVariant v)
      (high ⟨27,by scalar_tac⟩) (high ⟨28,by scalar_tac⟩) (high ⟨29,by scalar_tac⟩)
    let full := low ⟨0,by scalar_tac⟩*((((high ⟨0,by scalar_tac⟩+high ⟨1,by scalar_tac⟩)+high ⟨25,by scalar_tac⟩)+high ⟨30,by scalar_tac⟩)+transfer+fixed)
    let rate := low ⟨0,by scalar_tac⟩*nodes
    let note := (high ⟨1,by scalar_tac⟩+high ⟨30,by scalar_tac⟩)+transfer
    let domain := (high ⟨0,by scalar_tac⟩*1095958529+note*1095958531)+high ⟨25,by scalar_tac⟩*1095958530
    let length := (high ⟨0,by scalar_tac⟩*8+note*18)+high ⟨25,by scalar_tac⟩*16
    let initial := fun j : Fin (16#usize).val =>
      (if j.val<8 then full+rate else full)*absQM31 (arrayAt o.z j)
    fun j : Fin (16#usize).val => R0P.scheduleAbsorptionLiteral
      (low ⟨12,by scalar_tac⟩) fixed ((high ⟨3,by scalar_tac⟩+high ⟨32,by scalar_tac⟩)+two)
      (((((((high ⟨0,by scalar_tac⟩+high ⟨1,by scalar_tac⟩)+high ⟨2,by scalar_tac⟩)+
        high ⟨25,by scalar_tac⟩)+high ⟨26,by scalar_tac⟩)+high ⟨30,by scalar_tac⟩)+high ⟨31,by scalar_tac⟩)+eight)
      nodes (fun k => absQM31 (arrayAt o.z k)) j

#print axioms scheduleInitialValues
#print axioms scheduleAbsorptionValues
end AspisRefine.Semantic
