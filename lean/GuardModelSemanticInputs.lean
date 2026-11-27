import GuardModelSemanticCell
import GuardBridgeEarlyMGTable

/-! G2 finite ten-coordinate input dictionary for semantic cells. The row and
field values remain symbolic; only the ten possible round indices are split.
No 1024-row cube, field numeral recurrence, or rank computation is evaluated. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardBridgeEarlyDelta2
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlySplit
open PTOP.GuardBridgeEarlyMGTable PTOP.GuardBridgeEarlyWeightTable

 theorem semantic_exponent_m (j : Fin 10) : exponent (16+j.val)=mExponent j := by
  fin_cases j <;> simp [exponent,mExponent]

 theorem semantic_weight_m (j i : Fin 10) :
    semanticWeight (16+j.val) i.val=sourceScalar (F:=QM31) 0 i := by
  have h : 16+j.val≠27 := by omega
  simp [semanticWeight,sourceScalar,h]

 theorem semantic_weight_g (i : Fin 10) :
    semanticWeight 27 i.val=sourceScalar (F:=QM31) 16 i := by
  simp [semanticWeight,sourceScalar]

 theorem semantic_tower_m (j : Fin 10) :
    semanticTower (16+j.val)=mTower tower j := by
  have h : 16+j.val≠27 := by omega
  simp [semanticTower,mTower,h]

 theorem semanticPrefix_rowWeight {Ch : Type} (c : Public Ch)
    (row : Fin 1024) (i : Fin 10) :
    semanticPrefix c row.val i.val =
      rowWeight (fun k : Fin i.val => physicalRow row ⟨k.val,by omega⟩)
        ((List.ofFn c.alpha).take i.val) := by
  fin_cases i <;>
    simp [semanticPrefix,rowWeight,physicalRow,PTOP.TraceModelP.physicalRow,bit,
      Fin.prod_univ_succ,List.getD,List.ofFn_succ]

 theorem semanticLinear_split {Ch : Type} (c : Public Ch) (lane : Nat)
    (row : Fin 1024) (i : Fin 10) :
    semanticLinear c lane row.val i.val =
      linearForm (fun k : Fin i.val => semanticWeight lane k.val)
        ((List.ofFn c.alpha).take i.val)+
      linearForm (fun k : Fin (10-1-i.val) => semanticWeight lane (i.val+1+k.val))
        (booleanPoint (fun k : Fin (10-1-i.val) => physicalRow row ⟨i.val+1+k.val,by omega⟩)) := by
  fin_cases i <;>
    simp [semanticLinear,linearForm,booleanPoint,physicalRow,PTOP.TraceModelP.physicalRow,bit,
      Fin.sum_univ_succ,List.getD,List.ofFn_succ,mul_ite] <;> ring

 theorem semantic_boolean_linear (lane : Nat) (row : Fin 1024) :
    (∑ i : Fin 10, if bit row.val i.val then semanticWeight lane i.val else 0) =
      linearForm (fun i : Fin 10 => semanticWeight lane i.val) (booleanPoint (physicalRow row)) := by
  simp [linearForm,Fin.sum_univ_succ,booleanPoint,List.getD,physicalRow,PTOP.TraceModelP.physicalRow,bit,mul_ite]

#print axioms semantic_exponent_m
#print axioms semantic_weight_m
#print axioms semantic_weight_g
#print axioms semantic_tower_m
#print axioms semanticPrefix_rowWeight
#print axioms semanticLinear_split
#print axioms semantic_boolean_linear
end PTOP.GuardModel
