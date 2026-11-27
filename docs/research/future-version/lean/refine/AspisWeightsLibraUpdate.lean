import AspisWeightsLibraLoop

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] AspisR1.RoundPairing.quarter
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation
attribute [local irreducible] absE absQM31
noncomputable section

/-- Side zero writes exactly the first block and the first part of the cut block. -/
theorem weights_libra_update_zero_refines
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (h0 : ∀ j, CanonE (arrayAt ap0 j)) (h1 : ∀ j, CanonE (arrayAt ap1 j))
    (a0 a1 : WideExact)
    (e0 : ∀ j : Fin 4, absE (arrayAt ap0 j) = a0^j.val)
    (e1 : ∀ j : Fin 4, absE (arrayAt ap1 j) = a1^j.val)
    (q : aspis_core.field.QM31) (hq : CanonQM31 q)
    (w0 w1 w2 w3 : aspis_core.field.wide_exact.WideExact)
    : ∃ z0 z1, weightsLibraUpdate ap0 ap1 q 0#usize (Array.make 4#usize [w0,w1,w2,w3]) =
      .ok (Array.make 4#usize [z0,z1,w2,w3]) ∧ CanonE z0 ∧ CanonE z1 ∧
      absE z0 = AspisWeightsLibra.low a0 (algebraMap QM31Exact WideExact (absQM31 q)) *
        AspisWeightsLibra.all4 a1 (algebraMap QM31Exact WideExact (absQM31 q)) ∧
      absE z1 = AspisWeightsLibra.low a0 (algebraMap QM31Exact WideExact (absQM31 q)) *
        AspisWeightsLibra.first3 a1 (algebraMap QM31Exact WideExact (absQM31 q)) *
        (algebraMap QM31Exact WideExact (absQM31 q))^16 := by
  obtain ⟨low,f2,f3,all,q4,q16,hs,cl,cf2,cf3,ca,cq4,cq16,el,ef2,ef3,ea,eq4,eq16⟩ :=
    weights_libra_side_refines ap0 ap1 h0 h1 a0 a1 e0 e1 q hq
  obtain ⟨z0,hz0,cz0,ez0⟩ := wide_mul_refines low all cl ca
  obtain ⟨v,hv,cv,ev⟩ := wide_mul_refines low f3 cl cf3
  obtain ⟨z1,hz1,cz1,ez1⟩ := wide_mul_qm31_refines v q16 cv
  refine ⟨z0,z1,?_,cz0,cz1,?_,?_⟩
  · simp [weightsLibraUpdate,hs,hz0,hv,hz1,Array.update,Bind.bind]
    rfl
  · rw [ez0,el,ea]
  · rw [ez1,ev,el,ef3,eq16,map_pow]

/-- Side one completes the cut block and writes the remaining two blocks. -/
theorem weights_libra_update_one_refines
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (h0 : ∀ j, CanonE (arrayAt ap0 j)) (h1 : ∀ j, CanonE (arrayAt ap1 j))
    (a0 a1 : WideExact)
    (e0 : ∀ j : Fin 4, absE (arrayAt ap0 j) = a0^j.val)
    (e1 : ∀ j : Fin 4, absE (arrayAt ap1 j) = a1^j.val)
    (q : aspis_core.field.QM31) (hq : CanonQM31 q)
    (w0 w1 w2 w3 : aspis_core.field.wide_exact.WideExact)
    (hw1 : CanonE w1) :
    ∃ z1 z2 z3, weightsLibraUpdate ap0 ap1 q 1#usize (Array.make 4#usize [w0,w1,w2,w3]) =
      .ok (Array.make 4#usize [w0,z1,z2,z3]) ∧ CanonE z1 ∧ CanonE z2 ∧ CanonE z3 ∧
      absE z1 = absE w1 + AspisWeightsLibra.low a0 (algebraMap QM31Exact WideExact (absQM31 q)) *
        (AspisR1.RoundPairing.quarter * a1) ∧
      absE z2 = AspisWeightsLibra.low a0 (algebraMap QM31Exact WideExact (absQM31 q)) *
        AspisWeightsLibra.all4 a1 (algebraMap QM31Exact WideExact (absQM31 q)) *
        (algebraMap QM31Exact WideExact (absQM31 q))^4 ∧
      absE z3 = AspisWeightsLibra.low a0 (algebraMap QM31Exact WideExact (absQM31 q)) *
        AspisWeightsLibra.first2 a1 (algebraMap QM31Exact WideExact (absQM31 q)) *
        (algebraMap QM31Exact WideExact (absQM31 q))^20 := by
  obtain ⟨low,f2,f3,all,q4,q16,hs,cl,cf2,cf3,ca,cq4,cq16,el,ef2,ef3,ea,eq4,eq16⟩ :=
    weights_libra_side_refines ap0 ap1 h0 h1 a0 a1 e0 e1 q hq
  obtain ⟨t,ht,ct,et⟩ := wide_mul_m31_refines (arrayAt ap1 ⟨1,by scalar_tac⟩) weights.QUARTER (h1 _)
  obtain ⟨v,hv,cv,ev⟩ := wide_mul_refines low t cl ct
  obtain ⟨z1,hz1,cz1,ez1⟩ := wide_add_refines w1 v hw1 cv
  obtain ⟨v2,hv2,cv2,ev2⟩ := wide_mul_refines low all cl ca
  obtain ⟨z2,hz2,cz2,ez2⟩ := wide_mul_qm31_refines v2 q4 cv2
  obtain ⟨v3,hv3,cv3,ev3⟩ := wide_mul_refines low f2 cl cf2
  obtain ⟨q20,hq20,cq20,eq20⟩ := qm31_mul_refines q16 q4 cq16 cq4
  obtain ⟨z3,hz3,cz3,ez3⟩ := wide_mul_qm31_refines v3 q20 cv3
  have he := weights_quarter_map
    ((algebraMap QM31Exact WideExact).comp
      ((algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact)))
  change algebraMap QM31Exact WideExact (algebraMap CM31Exact QM31Exact
    (algebraMap M31Exact CM31Exact (absM31 weights.QUARTER))) =
      (AspisR1.RoundPairing.quarter : WideExact) at he
  simp only [arrayAt] at ht
  refine ⟨z1,z2,z3,?_,cz1,cz2,cz3,?_,?_,?_⟩
  · simp only [weightsLibraUpdate,hs,bind_ok]
    simp only [show (1#usize = 0#usize) = False from by decide,if_false]
    simp only [array_index_at ap1 1#usize (by scalar_tac)]
    simp [arrayAt,ht,hv,hz1,hv2,hz2,hv3,hq20,hz3,Array.index_usize,Array.update,Bind.bind]
    rfl
  · rw [ez1,ev,et,he,el,e1]
    norm_num
    <;> ring <;> simp
  · rw [ez2,ev2,el,ea,eq4,map_pow]
  · rw [ez3,ev3,el,ef2,eq20,eq16,eq4,map_mul,map_pow,map_pow]
    ring

#print axioms weights_libra_update_zero_refines
#print axioms weights_libra_update_one_refines
end
end AspisRefine
