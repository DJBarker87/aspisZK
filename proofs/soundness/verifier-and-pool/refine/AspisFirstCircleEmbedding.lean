import AspisFirstPhysicalAlgebra
import AspisFirstPhysicalDefinitions

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder AspisCircleTensorBinding AspisV7ExactOneFoldDomains AspisWide.FinalEncoder

/-- The tower maps and the model's direct prime-field map agree by uniqueness
of maps from ZMod P, without a changed geometry or a coordinate hypothesis. -/
theorem first_circle_x_embedding (q : Fin 262144) :
    algebraMap QM31Exact AspisWideTower.WideExact (firstBase (exactCircleX (K := M31Exact) q)) =
      exactCircleX (K := AspisWideTower.WideExact) q := by
  have h : ((algebraMap QM31Exact AspisWideTower.WideExact).comp firstBaseHom).comp
      (algebraMap (ZMod AspisCircleGroupOrder.P) M31Exact) =
      algebraMap (ZMod AspisCircleGroupOrder.P) AspisWideTower.WideExact := Subsingleton.elim _ _
  simpa only [exactCircleX,RingHom.comp_apply,firstBaseHom,firstBase] using
    RingHom.congr_fun h (X (storedInitialFibrePoint20 q))

theorem first_circle_y_embedding (q : Fin 262144) :
    algebraMap QM31Exact AspisWideTower.WideExact (firstBase (exactCircleY (K := M31Exact) q)) =
      exactCircleY (K := AspisWideTower.WideExact) q := by
  have h : ((algebraMap QM31Exact AspisWideTower.WideExact).comp firstBaseHom).comp
      (algebraMap (ZMod AspisCircleGroupOrder.P) M31Exact) =
      algebraMap (ZMod AspisCircleGroupOrder.P) AspisWideTower.WideExact := Subsingleton.elim _ _
  simpa only [exactCircleY,RingHom.comp_apply,firstBaseHom,firstBase] using
    RingHom.congr_fun h (storedInitialFibrePoint20 q).1.2

/-- Direct source/query encoding, then the unchanged model geometry. -/
theorem first_physical_circle_model (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (q : Fin 22 → Fin 262144)
    (hq : ∀ j : Fin 22, (queries.val[j.val]'(by simp)).val = (q j).val)
    (j : Fin 22) (k : Fin 4) :
    algebraMap QM31Exact AspisWideTower.WideExact (firstPhysicalCircle queries rho j k) =
      firstRadixWeight ((algebraMap QM31Exact AspisWideTower.WideExact (absQM31 rho)) ^ j.val)
        (exactCircleX (K := AspisWideTower.WideExact) (q j))
        (exactCircleY (K := AspisWideTower.WideExact) (q j)) k := by
  have ev : (queries.val.getD j.val 0#u32).val = (q j).val := by
    simpa [List.getD_eq_getElem?_getD] using hq j
  have hb : (queries.val.getD j.val 0#u32).val < 262144 := by rw [ev]; exact (q j).isLt
  have eq : (⟨(queries.val.getD j.val 0#u32).val,hb⟩ : Fin 262144) = q j := Fin.ext ev
  unfold firstPhysicalCircle
  rw [geometry_query_model_valid _ hb,geometry_query_model_valid _ hb,eq]
  simp only [modelGeometry]
  rw [first_circle_weight_map,first_circle_x_embedding,first_circle_y_embedding,map_pow]

#print axioms first_circle_x_embedding
#print axioms first_circle_y_embedding
#print axioms first_physical_circle_model
end AspisRefine
