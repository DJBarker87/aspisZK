import AspisSecondCoefficientsLoop

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- The exact line-slot selection in the source recovers the unchanged
second-fold transform when the proved constructor invariant is supplied. -/
theorem second_coefficient_channel (u : Fin 262144)
    (v : Fin 4 → AspisWideTower.WideExact) (weight : QM31Exact) (l : CoeffLine)
    (h0 : absQM31 (l.val[0]'(by simp)) = weight/4)
    (h3 : absQM31 (l.val[3]'(by simp)) = weight/4 *
      algebraMap M31Exact QM31Exact ((modelGeometry u ⟨4,by decide⟩)⁻¹))
    (k : Fin 4) :
    finalSecondRaw ((modelGeometry u ⟨2,by decide⟩)⁻¹)
      ((modelGeometry u ⟨3,by decide⟩)⁻¹) v k *
      algebraMap QM31Exact AspisWideTower.WideExact
        (absQM31 (l.val[if k.val < 2 then 0 else 3]'(by split <;> simp))) =
      algebraMap QM31Exact AspisWideTower.WideExact weight *
        AspisR1.SecondFoldRestoration.transform (AspisR1.parentIndex u) v k := by
  have hm : (algebraMap QM31Exact AspisWideTower.WideExact).comp
      (algebraMap M31Exact QM31Exact) = algebraMap M31Exact AspisWideTower.WideExact := Subsingleton.elim _ _
  have maps (x : M31Exact) : algebraMap QM31Exact AspisWideTower.WideExact
      (algebraMap M31Exact QM31Exact x) = algebraMap M31Exact AspisWideTower.WideExact x :=
    RingHom.congr_fun hm x
  have scale : algebraMap QM31Exact AspisWideTower.WideExact
      (absQM31 (l.val[if k.val < 2 then 0 else 3]'(by split <;> simp))) =
      algebraMap QM31Exact AspisWideTower.WideExact weight / 4 *
        if k.val < 2 then 1 else algebraMap M31Exact AspisWideTower.WideExact
          ((modelGeometry u ⟨4,by decide⟩)⁻¹) := by
    by_cases hk : k.val < 2
    · simp only [hk,ite_true,h0,map_div₀,map_ofNat,mul_one]
    · simp only [hk,ite_false,h3,map_mul,map_div₀,map_ofNat,maps]
  rw [scale,final_second_raw_scaled]
  rw [congrFun (final_shared_model_geometry u v) k]

#print axioms second_coefficient_channel
end AspisRefine
