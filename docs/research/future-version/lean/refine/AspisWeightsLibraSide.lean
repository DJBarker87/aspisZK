import AspisWeightsInactiveCompose
import AspisWeightsLibraFactor
import AspisQM31SquareRefine

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] AspisR1.RoundPairing.quarter
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation
attribute [local irreducible] absE absQM31
noncomputable section

/-- The source high-block term, including its quarter scale. -/
theorem weights_libra_term_refines
    (p : aspis_core.field.wide_exact.WideExact) (q : aspis_core.field.QM31)
    (hp : CanonE p) :
    ∃ z, (do
      let v ← aspis_core.field.wide_exact.WideExact.mul_qm31 p q
      aspis_core.field.wide_exact.WideExact.mul_m31 v weights.QUARTER) = .ok z ∧
      CanonE z ∧ absE z = AspisR1.RoundPairing.quarter * absE p *
        algebraMap QM31Exact WideExact (absQM31 q) := by
  obtain ⟨v,hv,cv,ev⟩ := wide_mul_qm31_refines p q hp
  obtain ⟨z,hz,cz,ez⟩ := wide_mul_m31_refines v weights.QUARTER cv
  have he := weights_quarter_map
    ((algebraMap QM31Exact WideExact).comp
      ((algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact)))
  change algebraMap QM31Exact WideExact (algebraMap CM31Exact QM31Exact
    (algebraMap M31Exact CM31Exact (absM31 weights.QUARTER))) =
      (AspisR1.RoundPairing.quarter : WideExact) at he
  refine ⟨z,by simp [Bind.bind,hv,hz],cz,?_⟩
  rw [ez,ev,he]
  ring

/-- Common straight-line prefix of each emitted side iteration. -/
def weightsLibraSide
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (q : aspis_core.field.QM31) : Result
      (aspis_core.field.wide_exact.WideExact × aspis_core.field.wide_exact.WideExact ×
       aspis_core.field.wide_exact.WideExact × aspis_core.field.wide_exact.WideExact ×
       aspis_core.field.QM31 × aspis_core.field.QM31) := do
  let q1 ← aspis_core.field.QM31.mul aspis_core.field.QM31.ONE q
  let q2 ← aspis_core.field.QM31.mul q1 q
  let q3 ← aspis_core.field.QM31.mul q2 q
  let _ ← aspis_core.field.QM31.mul q3 q
  let q4 ← aspis_core.field.QM31.square q2
  let q8 ← aspis_core.field.QM31.square q4
  let q12 ← aspis_core.field.QM31.mul q8 q4
  let q16 ← aspis_core.field.QM31.square q8
  let low ← weights.Weights.scalar_factor
    (Array.make 4#usize [aspis_core.field.QM31.ONE,q1,q2,q3]) ap0
  let t0 ← (do
    let v ← aspis_core.field.wide_exact.WideExact.mul_qm31 (weightsPermWide ap1 0) aspis_core.field.QM31.ONE
    aspis_core.field.wide_exact.WideExact.mul_m31 v weights.QUARTER)
  let t1 ← (do
    let v ← aspis_core.field.wide_exact.WideExact.mul_qm31 (weightsPermWide ap1 1) q4
    aspis_core.field.wide_exact.WideExact.mul_m31 v weights.QUARTER)
  let t2 ← (do
    let v ← aspis_core.field.wide_exact.WideExact.mul_qm31 (weightsPermWide ap1 2) q8
    aspis_core.field.wide_exact.WideExact.mul_m31 v weights.QUARTER)
  let t3 ← (do
    let v ← aspis_core.field.wide_exact.WideExact.mul_qm31 (weightsPermWide ap1 3) q12
    aspis_core.field.wide_exact.WideExact.mul_m31 v weights.QUARTER)
  let first2 ← aspis_core.field.wide_exact.WideExact.add t0 t1
  let first3 ← aspis_core.field.wide_exact.WideExact.add first2 t2
  let all ← aspis_core.field.wide_exact.WideExact.add first3 t3
  .ok (low,first2,first3,all,q4,q16)

/-- Powers-array hypotheses are local representation identities; the public
composition will obtain them by executing powers. -/
theorem weights_libra_side_refines
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (h0 : ∀ j, CanonE (arrayAt ap0 j)) (h1 : ∀ j, CanonE (arrayAt ap1 j))
    (a0 a1 : WideExact)
    (e0 : ∀ j : Fin 4, absE (arrayAt ap0 j) = a0^j.val)
    (e1 : ∀ j : Fin 4, absE (arrayAt ap1 j) = a1^j.val)
    (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    ∃ low first2 first3 all q4 q16,
      weightsLibraSide ap0 ap1 q = .ok (low,first2,first3,all,q4,q16) ∧
      CanonE low ∧ CanonE first2 ∧ CanonE first3 ∧ CanonE all ∧
      CanonQM31 q4 ∧ CanonQM31 q16 ∧
      absE low = AspisWeightsLibra.low a0 (algebraMap QM31Exact WideExact (absQM31 q)) ∧
      absE first2 = AspisWeightsLibra.first2 a1 (algebraMap QM31Exact WideExact (absQM31 q)) ∧
      absE first3 = AspisWeightsLibra.first3 a1 (algebraMap QM31Exact WideExact (absQM31 q)) ∧
      absE all = AspisWeightsLibra.all4 a1 (algebraMap QM31Exact WideExact (absQM31 q)) ∧
      absQM31 q4 = absQM31 q^4 ∧ absQM31 q16 = absQM31 q^16 := by
  obtain ⟨q1,hq1,cq1,eq1⟩ := qm31_mul_refines aspis_core.field.QM31.ONE q qm31_one_canon hq
  obtain ⟨q2,hq2,cq2,eq2⟩ := qm31_mul_refines q1 q cq1 hq
  obtain ⟨q3,hq3,cq3,eq3⟩ := qm31_mul_refines q2 q cq2 hq
  obtain ⟨qdiscard,hqdiscard,cqdiscard,eqdiscard⟩ := qm31_mul_refines q3 q cq3 hq
  obtain ⟨q4,hq4,cq4,eq4⟩ := qm31_square_refines q2 cq2
  obtain ⟨q8,hq8,cq8,eq8⟩ := qm31_square_refines q4 cq4
  obtain ⟨q12,hq12,cq12,eq12⟩ := qm31_mul_refines q8 q4 cq8 cq4
  obtain ⟨q16,hq16,cq16,eq16⟩ := qm31_square_refines q8 cq8
  obtain ⟨low,hlow,clow,elow⟩ := weights_scalar_array_refines (Array.make 4#usize [aspis_core.field.QM31.ONE,q1,q2,q3]) ap0 h0
  obtain ⟨v0,hv0,cv0,ev0⟩ := wide_mul_qm31_refines (weightsPermWide ap1 0) aspis_core.field.QM31.ONE (h1 _)
  obtain ⟨t0,ht0,ct0,et0⟩ := wide_mul_m31_refines v0 weights.QUARTER cv0
  obtain ⟨v1,hv1,cv1,ev1⟩ := wide_mul_qm31_refines (weightsPermWide ap1 1) q4 (h1 _)
  obtain ⟨t1,ht1,ct1,et1⟩ := wide_mul_m31_refines v1 weights.QUARTER cv1
  obtain ⟨v2,hv2,cv2,ev2⟩ := wide_mul_qm31_refines (weightsPermWide ap1 2) q8 (h1 _)
  obtain ⟨t2,ht2,ct2,et2⟩ := wide_mul_m31_refines v2 weights.QUARTER cv2
  obtain ⟨v3,hv3,cv3,ev3⟩ := wide_mul_qm31_refines (weightsPermWide ap1 3) q12 (h1 _)
  obtain ⟨t3,ht3,ct3,et3⟩ := wide_mul_m31_refines v3 weights.QUARTER cv3
  obtain ⟨first2,hfirst2,cfirst2,efirst2⟩ := wide_add_refines t0 t1 ct0 ct1
  obtain ⟨first3,hfirst3,cfirst3,efirst3⟩ := wide_add_refines first2 t2 cfirst2 ct2
  obtain ⟨all,hall,call,eall⟩ := wide_add_refines first3 t3 cfirst3 ct3
  have he := weights_quarter_map
    ((algebraMap QM31Exact WideExact).comp
      ((algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact)))
  change algebraMap QM31Exact WideExact (algebraMap CM31Exact QM31Exact
    (algebraMap M31Exact CM31Exact (absM31 weights.QUARTER))) =
      (AspisR1.RoundPairing.quarter : WideExact) at he
  refine ⟨low,first2,first3,all,q4,q16,?_,clow,cfirst2,cfirst3,call,cq4,cq16,?_,?_,?_,?_,?_,?_⟩
  · simp only [weightsLibraSide,hq1,hq2,hq3,hqdiscard,hq4,hq8,hq12,hq16,hlow,
      hv0,hv1,hv2,hv3,ht0,ht1,ht2,ht3,hfirst2,hfirst3,hall,bind_ok]
  · rw [elow,weights_scalar_value_powers _ ap0 a0 e0]
    simp only [AspisWeightsFactors.scalarFactor,Fin.sum_univ_four]
    simp [arrayAt,eq1,eq2,eq3,absQM31_one,AspisWeightsLibra.low,map_mul,map_pow]
    <;> ring <;> simp
  · rw [efirst2,et0,et1]
    simp only [weights_perm_powers ap1 a1 e1,eq1,eq2,eq4,eq8,eq12,absQM31_one,
      ev0,ev1,ev2,ev3,he,map_one,map_mul,map_pow,AspisWeightsLibra.first2,AspisWeightsLibra.first3,
      AspisWeightsLibra.first2,AspisWeightsLibra.term]
    norm_num
    <;> ring <;> simp
  · rw [efirst3,efirst2,et0,et1,et2]
    simp only [weights_perm_powers ap1 a1 e1,eq1,eq2,eq4,eq8,eq12,absQM31_one,
      ev0,ev1,ev2,ev3,he,map_one,map_mul,map_pow,AspisWeightsLibra.first3,AspisWeightsLibra.first3,
      AspisWeightsLibra.first2,AspisWeightsLibra.term]
    norm_num
    <;> ring <;> simp
  · rw [eall,efirst3,efirst2,et0,et1,et2,et3]
    simp only [weights_perm_powers ap1 a1 e1,eq1,eq2,eq4,eq8,eq12,absQM31_one,
      ev0,ev1,ev2,ev3,he,map_one,map_mul,map_pow,AspisWeightsLibra.all4,AspisWeightsLibra.first3,
      AspisWeightsLibra.first2,AspisWeightsLibra.term]
    norm_num
    <;> ring <;> simp
  · rw [eq4,eq2,eq1,absQM31_one]
    ring
  · rw [eq16,eq8,eq4,eq2,eq1,absQM31_one]
    ring

#print axioms weights_libra_term_refines
#print axioms weights_libra_side_refines
end
end AspisRefine
