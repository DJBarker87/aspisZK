import AspisSecondFoldAlgebra
import AspisWideArithmeticRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

abbrev SecondValues := Array aspis_core.field.wide_exact.WideExact 4#usize

/-- The four unscaled values actually passed to push_e in second_fold. -/
noncomputable def finalSecondRaw (ix iy : M31Exact) (v : Fin 4 → AspisWideTower.WideExact) :
    Fin 4 → AspisWideTower.WideExact :=
  let x := algebraMap QM31Exact AspisWideTower.WideExact (algebraMap M31Exact QM31Exact ix)
  let y := algebraMap QM31Exact AspisWideTower.WideExact (algebraMap M31Exact QM31Exact iy)
  ![v 0+v 1+(v 2+v 3),(v 0-v 1)*x+(v 3-v 2)*y,
    (v 0+v 1)-(v 2+v 3),(v 0-v 1)*x-(v 3-v 2)*y]

/-- Exact emitted arithmetic prefix, including d2=v3-v2 and the two raw
geometry scalars. Canonicality is established for every intermediate. -/
theorem final_second_arithmetic (v : SecondValues) (ix iy : aspis_core.field.M31)
    (cv : ∀ k : Fin 4, CanonE (v.val[k.val]'(by simp))) :
    ∃ u w d1 d2 p1 p2 a b c d,
      aspis_core.field.wide_exact.WideExact.add (v.val[0]'(by simp)) (v.val[1]'(by simp)) = Result.ok u ∧
      aspis_core.field.wide_exact.WideExact.add (v.val[2]'(by simp)) (v.val[3]'(by simp)) = Result.ok w ∧
      aspis_core.field.wide_exact.WideExact.sub (v.val[0]'(by simp)) (v.val[1]'(by simp)) = Result.ok d1 ∧
      aspis_core.field.wide_exact.WideExact.sub (v.val[3]'(by simp)) (v.val[2]'(by simp)) = Result.ok d2 ∧
      aspis_core.field.wide_exact.WideExact.mul_m31 d1 ix = Result.ok p1 ∧
      aspis_core.field.wide_exact.WideExact.mul_m31 d2 iy = Result.ok p2 ∧
      aspis_core.field.wide_exact.WideExact.add u w = Result.ok a ∧
      aspis_core.field.wide_exact.WideExact.add p1 p2 = Result.ok b ∧
      aspis_core.field.wide_exact.WideExact.sub u w = Result.ok c ∧
      aspis_core.field.wide_exact.WideExact.sub p1 p2 = Result.ok d ∧
      (∀ k : Fin 4, CanonE ((Array.make 4#usize [a,b,c,d]).val[k.val]'(by simp))) ∧
      (∀ k : Fin 4, absE ((Array.make 4#usize [a,b,c,d]).val[k.val]'(by simp)) =
        finalSecondRaw (absM31 ix) (absM31 iy) (fun k => absE (v.val[k.val]'(by simp))) k) := by
  obtain ⟨u,hu,cu,eu⟩ := wide_add_refines _ _ (cv 0) (cv 1)
  obtain ⟨w,hw,cw,ew⟩ := wide_add_refines _ _ (cv 2) (cv 3)
  obtain ⟨d1,hd1,cd1,ed1⟩ := wide_sub_refines _ _ (cv 0) (cv 1)
  obtain ⟨d2,hd2,cd2,ed2⟩ := wide_sub_refines _ _ (cv 3) (cv 2)
  obtain ⟨p1,hp1,cp1,ep1⟩ := wide_mul_m31_refines d1 ix cd1
  obtain ⟨p2,hp2,cp2,ep2⟩ := wide_mul_m31_refines d2 iy cd2
  obtain ⟨a,ha,ca,ea⟩ := wide_add_refines u w cu cw
  obtain ⟨b,hb,cb,eb⟩ := wide_add_refines p1 p2 cp1 cp2
  obtain ⟨c,hc,cc,ec⟩ := wide_sub_refines u w cu cw
  obtain ⟨d,hd,cd,ed⟩ := wide_sub_refines p1 p2 cp1 cp2
  have hm : (algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact) =
      algebraMap M31Exact QM31Exact := Subsingleton.elim _ _
  have epi : ∀ x : M31Exact, algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact x) =
      algebraMap M31Exact QM31Exact x := fun x => RingHom.congr_fun hm x
  refine ⟨u,w,d1,d2,p1,p2,a,b,c,d,hu,hw,hd1,hd2,hp1,hp2,ha,hb,hc,hd,?_,?_⟩
  · intro k; rcases k with ⟨k,hk⟩; interval_cases k <;> simpa using (by assumption : CanonE _)
  · intro k; rcases k with ⟨k,hk⟩; interval_cases k <;>
      simp [finalSecondRaw,ea,eb,ec,ed,eu,ew,ep1,ep2,ed1,ed2,epi]

/-- Exact quarter/rho scaling, keeping geometry's slot-3 sign. -/
theorem final_second_raw_scaled (ix iy iz : M31Exact) (weight : QM31Exact)
    (v : Fin 4 → AspisWideTower.WideExact) (k : Fin 4) :
    finalSecondRaw ix iy v k *
      (algebraMap QM31Exact AspisWideTower.WideExact weight / 4 *
        if k.val < 2 then 1 else algebraMap M31Exact AspisWideTower.WideExact iz) =
      algebraMap QM31Exact AspisWideTower.WideExact weight *
        finalSharedChannels (algebraMap M31Exact AspisWideTower.WideExact ix)
          (algebraMap M31Exact AspisWideTower.WideExact iy)
          (algebraMap M31Exact AspisWideTower.WideExact iz) v k := by
  have hm : (algebraMap QM31Exact AspisWideTower.WideExact).comp (algebraMap M31Exact QM31Exact) =
      algebraMap M31Exact AspisWideTower.WideExact := Subsingleton.elim _ _
  have epi : ∀ x : M31Exact, algebraMap QM31Exact AspisWideTower.WideExact
      (algebraMap M31Exact QM31Exact x) = algebraMap M31Exact AspisWideTower.WideExact x :=
    fun x => RingHom.congr_fun hm x
  rcases k with ⟨k,hk⟩; interval_cases k <;>
    simp [finalSecondRaw,finalSharedChannels,epi,div_eq_mul_inv] <;> ring

#print axioms final_second_arithmetic
#print axioms final_second_raw_scaled
end AspisRefine
