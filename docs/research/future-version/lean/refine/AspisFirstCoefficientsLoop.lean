import AspisFirstCoefficientsStep

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Partial-loop invariant; the constructor starts with the empty prefix. -/
noncomputable def FirstCoefficientPrefix
    (g : aspis_r1_cost_probe.verifier.QueryGeometry) (rho : QM31Exact) (i : Nat)
    (circle : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (powers : alloc.vec.Vec aspis_core.field.QM31) : Prop :=
  ∀ j (hj : j < i), ∃ (hc : j < circle.val.length) (hp : j < powers.val.length)
    (hg : j < g.inverses.val.length),
    CanonQM31 (powers.val[j]'hp) ∧ absQM31 (powers.val[j]'hp) = rho^j ∧
    ∀ k : Fin 4, CanonQM31 ((circle.val[j]'hc).val[k.val]'(by simp)) ∧
      absQM31 ((circle.val[j]'hc).val[k.val]'(by simp)) = firstCircle (rho^j)
        (absM31 ((g.inverses.val[j]'hg).val[0]'(by simp)))
        (absM31 ((g.inverses.val[j]'hg).val[1]'(by simp))) k

/-- The actual emitted loop, by induction on remaining query count.
All prefix/geometry hypotheses here are internal invariants; this theorem
alone is not the constructor refinement. -/
theorem first_coefficients_loop (rho power : aspis_core.field.QM31)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry) (i : Usize)
    (line : alloc.vec.Vec (Array aspis_core.field.QM31 6#usize))
    (circle : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (powers : alloc.vec.Vec aspis_core.field.QM31)
    (cr : CanonQM31 rho) (cp : CanonQM31 power) (hi : i.val ≤ 22)
    (hs : g.start.val = 0) (lg : g.inverses.val.length = 22)
    (cl : line.val.length = 22) (cc : circle.val.length = 22)
    (ct : powers.val.length = 22)
    (cg : ∀ j (hj : j < 22) (k : Fin 5), CanonM31
      ((g.inverses.val[j]'(by omega)).val[k.val]'(by simp)))
    (ep : absQM31 power = absQM31 rho ^ i.val)
    (pre : FirstCoefficientPrefix g (absQM31 rho) i.val circle powers) :
    ∃ line1 circle1 powers1,
      aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop ⟨i,22#usize⟩
        rho g line circle powers power = Result.ok (line1,circle1,powers1) ∧
      line1.val.length = 22 ∧ circle1.val.length = 22 ∧ powers1.val.length = 22 ∧
      FirstCoefficientPrefix g (absQM31 rho) 22 circle1 powers1 := by
  generalize he : 22-i.val = n
  induction n generalizing i line circle powers power with
  | zero =>
    have ei : i.val = 22 := by omega
    refine ⟨line,circle,powers,?_,cl,cc,ct,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop.body,
        usize_range_next_ge i 22#usize (by change 22 ≤ i.val; omega),bind_ok]
    · simpa only [ei] using pre
  | succ n ih =>
    have hil : i.val < 22 := by omega
    obtain ⟨row,lr,next,t,et,hstep,cn,en,erow⟩ := first_coefficients_step
      rho power g i 22#usize line circle powers cr cp hil (by omega)
      (by omega) (by omega) (by omega) (by omega) (by
        intro k; simpa only [hs,Nat.sub_zero] using cg i.val hil k)
    have lc : (alloc.vec.Vec.set circle i row).val.length = 22 := by simp [cc]
    have lp : (alloc.vec.Vec.set powers i power).val.length = 22 := by simp [ct]
    have ll : (alloc.vec.Vec.set line i lr).val.length = 22 := by simp [cl]
    have ep1 : absQM31 next = absQM31 rho ^ t.val := by rw [en,ep,et,pow_succ]
    have pre1 : FirstCoefficientPrefix g (absQM31 rho) t.val
        (alloc.vec.Vec.set circle i row) (alloc.vec.Vec.set powers i power) := by
      intro j hj
      refine ⟨by omega,by omega,by omega,?_⟩
      by_cases hji : i.val = j
      · subst j
        simp only [alloc.vec.Vec.set_val_eq,List.getElem_set_self]
        refine ⟨cp,ep,?_⟩
        intro k
        simpa only [hs,Nat.sub_zero,ep] using erow k
      · obtain ⟨hc,hp,hg,cj,ej,ejrow⟩ := pre j (by omega)
        simpa only [alloc.vec.Vec.set_val_eq,List.getElem_set_ne hji] using
          And.intro cj (And.intro ej ejrow)
    obtain ⟨l,c,p,hloop,llf,lcf,lpf,hfinal⟩ := ih next t
      (alloc.vec.Vec.set line i lr) (alloc.vec.Vec.set circle i row)
      (alloc.vec.Vec.set powers i power) cn (by omega) ll lc lp cg ep1 pre1 (by omega)
    refine ⟨l,c,p,?_,llf,lcf,lpf,hfinal⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.coefficients_loop at hloop ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using hloop

#print axioms first_coefficients_loop
end AspisRefine
