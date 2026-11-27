import AspisWeightsLibraUpdate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation
noncomputable section

/-- Exact two-side execution on the entire emitted domain. -/
theorem weights_factored_s2_libra_exact
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (extra : Array aspis_core.field.QM31 2#usize) :
    weights.factored_s2_libra_weights ap0 ap1 extra = (do
      let w ← weightsLibraUpdate ap0 ap1 (arrayAt extra ⟨0,by scalar_tac⟩) 0#usize
        (Array.repeat 4#usize aspis_core.field.wide_exact.WideExact.ZERO)
      weightsLibraUpdate ap0 ap1 (arrayAt extra ⟨1,by scalar_tac⟩) 1#usize w) := by
  have inc0 : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    UScalar.val_eq_imp _ _ (small_increment _ (by scalar_tac))
  have inc1 : Usize.wrapping_add 1#usize 1#usize = 2#usize :=
    UScalar.val_eq_imp _ _ (small_increment _ (by scalar_tac))
  have hn := usize_range_next_ge 2#usize 2#usize (by scalar_tac)
  have tail (w : Array aspis_core.field.wide_exact.WideExact 4#usize) :
      weights.factored_s2_libra_weights_loop {start := 2#usize, «end» := 2#usize}
        ap0 ap1 extra w = .ok w := by
    unfold weights.factored_s2_libra_weights_loop
    rw [loop]
    simp [weights.factored_s2_libra_weights_loop.body,hn,uncurry]
  have step (w : Array aspis_core.field.wide_exact.WideExact 4#usize) :
      weights.factored_s2_libra_weights_loop {start := 1#usize, «end» := 2#usize}
        ap0 ap1 extra w = weightsLibraUpdate ap0 ap1 (arrayAt extra ⟨1,by scalar_tac⟩) 1#usize w := by
    unfold weights.factored_s2_libra_weights_loop at tail ⊢
    rw [loop]
    simp [weights_libra_body_exact ap0 ap1 extra w 1#usize (by scalar_tac),
      inc1,Std.bind_assoc,tail]
  unfold weights.factored_s2_libra_weights_loop at step
  unfold weights.factored_s2_libra_weights weights.factored_s2_libra_weights_loop
  rw [loop]
  simp [weights_libra_body_exact ap0 ap1 extra _ 0#usize (by scalar_tac),
    inc0,Std.bind_assoc,weights.factored_s2_libra_weights_loop,step]

/-- The pinned source computes the pre-existing factored geometric formula. -/
theorem weights_factored_s2_libra_refines
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (h0 : ∀ j, CanonE (arrayAt ap0 j)) (h1 : ∀ j, CanonE (arrayAt ap1 j))
    (a0 a1 : WideExact)
    (e0 : ∀ j : Fin 4, absE (arrayAt ap0 j) = a0^j.val)
    (e1 : ∀ j : Fin 4, absE (arrayAt ap1 j) = a1^j.val)
    (extra : Array aspis_core.field.QM31 2#usize)
    (he : ∀ j, CanonQM31 (arrayAt extra j)) :
    ∃ w, weights.factored_s2_libra_weights ap0 ap1 extra = .ok w ∧
      (∀ j, CanonE (arrayAt w j)) ∧
      ∀ j : Fin 4, absE (arrayAt w j) = AspisWeightsLibra.factored a0 a1
        (algebraMap QM31Exact WideExact (absQM31 (arrayAt extra ⟨0,by scalar_tac⟩)))
        (algebraMap QM31Exact WideExact (absQM31 (arrayAt extra ⟨1,by scalar_tac⟩))) j := by
  obtain ⟨v0,v1,hv,cv0,cv1,ev0,ev1⟩ := weights_libra_update_zero_refines
    ap0 ap1 h0 h1 a0 a1 e0 e1 (arrayAt extra ⟨0,by scalar_tac⟩) (he _)
    aspis_core.field.wide_exact.WideExact.ZERO aspis_core.field.wide_exact.WideExact.ZERO
    aspis_core.field.wide_exact.WideExact.ZERO aspis_core.field.wide_exact.WideExact.ZERO
  obtain ⟨z1,z2,z3,hz,cz1,cz2,cz3,ez1,ez2,ez3⟩ := weights_libra_update_one_refines
    ap0 ap1 h0 h1 a0 a1 e0 e1 (arrayAt extra ⟨1,by scalar_tac⟩) (he _)
    v0 v1 aspis_core.field.wide_exact.WideExact.ZERO aspis_core.field.wide_exact.WideExact.ZERO cv1
  refine ⟨Array.make 4#usize [v0,z1,z2,z3],?_,?_,?_⟩
  · rw [weights_factored_s2_libra_exact]
    have hr : Array.repeat 4#usize aspis_core.field.wide_exact.WideExact.ZERO =
        Array.make 4#usize [aspis_core.field.wide_exact.WideExact.ZERO,
          aspis_core.field.wide_exact.WideExact.ZERO,aspis_core.field.wide_exact.WideExact.ZERO,
          aspis_core.field.wide_exact.WideExact.ZERO] := rfl
    rw [hr,hv]
    simpa only [bind_ok] using hz
  · intro j
    fin_cases j <;> simp [arrayAt,cv0,cz1,cz2,cz3]
  · intro j
    fin_cases j <;> simp [arrayAt,AspisWeightsLibra.factored,ev0,ev1,ez1,ez2,ez3]

#print axioms weights_factored_s2_libra_exact
#print axioms weights_factored_s2_libra_refines
end
end AspisRefine
