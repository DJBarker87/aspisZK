import AspisSecondCoefficientsStep

set_option maxHeartbeats 800000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- Prefix invariant for the two line entries consumed by second_fold, and
for all canonical line entries and powers. -/
def secondCoefficientRow (l : CoeffLine) (p : aspis_core.field.QM31)
    (weight iz : QM31Exact) : Prop :=
  (∀ k : Fin 6, CanonQM31 (l.val[k.val]'(by simp))) ∧
  absQM31 (l.val[0]'(by simp)) = weight/4 ∧
  absQM31 (l.val[3]'(by simp)) = weight/4*iz ∧ CanonQM31 p ∧ absQM31 p = weight

/-- Inductive execution of all remaining coefficient iterations. The geometry
premise is an accessor invariant; the coefficient conclusions are proved. -/
theorem second_coefficients_loop (rho : aspis_core.field.QM31)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry) (iz : Nat → QM31Exact)
    (cr : CanonQM31 rho)
    (hg : ∀ i : Usize, i.val < 22 → ∃ a : Array aspis_core.field.M31 5#usize,
      aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i = .ok a ∧
      (∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp))) ∧
      algebraMap M31Exact QM31Exact (absM31 (a.val[4]'(by simp))) = iz i.val)
    (it : core.ops.range.Range Usize)
    (line : alloc.vec.Vec CoeffLine) (circle : alloc.vec.Vec CoeffCircle)
    (powers : alloc.vec.Vec aspis_core.field.QM31) (power : aspis_core.field.QM31)
    (he : it.end = 22#usize) (hi : it.start.val ≤ 22)
    (ll : line.val.length = 22) (lc : circle.val.length = 22) (lp : powers.val.length = 22)
    (cp : CanonQM31 power) (ep : absQM31 power = absQM31 rho ^ it.start.val)
    (hpref : ∀ j (hj : j < it.start.val),
      secondCoefficientRow (line.val[j]'(by omega)) (powers.val[j]'(by omega))
        (absQM31 rho ^ j) (iz j)) :
    ∃ line' circle' powers', coefficients_loop it rho g line circle powers power =
        .ok (line',circle',powers') ∧
      ∃ (ll' : line'.val.length = 22) (_lc' : circle'.val.length = 22)
        (lp' : powers'.val.length = 22),
      ∀ j (hj : j < 22), secondCoefficientRow
        (line'.val[j]'(by omega)) (powers'.val[j]'(by omega)) (absQM31 rho ^ j) (iz j) := by
  generalize hn : 22-it.start.val = n
  induction n generalizing it line circle powers power with
  | zero =>
    have hs : it.start.val = 22 := by omega
    have hx := Final.range_next_none it (by simp [he]; omega)
    refine ⟨line,circle,powers,?_,ll,lc,lp,?_⟩
    · unfold coefficients_loop
      rw [loop]
      simp [coefficients_loop.body,hx]
    · intro j hj
      exact hpref j (by omega)
  | succ n ih =>
    have hj : it.start.val < 22 := by omega
    obtain ⟨a,ha,ca,ea⟩ := hg it.start hj
    obtain ⟨it',l,c,power',hh,hs,he',cl,el0,el3,cp',ep'⟩ :=
      second_coefficients_step rho g it line circle powers power (by simp [he]; omega)
        (by simp [he]) ll lc lp a ha ca cp cr
    let line1 := alloc.vec.Vec.set line it.start l
    let circle1 := alloc.vec.Vec.set circle it.start c
    let powers1 := alloc.vec.Vec.set powers it.start power
    have ll1 : line1.val.length = 22 := by simp [line1,ll]
    have lc1 : circle1.val.length = 22 := by simp [circle1,lc]
    have lp1 : powers1.val.length = 22 := by simp [powers1,lp]
    have prefix1 : ∀ j (hj' : j < it'.start.val),
        secondCoefficientRow (line1.val[j]'(by omega)) (powers1.val[j]'(by omega))
          (absQM31 rho ^ j) (iz j) := by
      intro j hj'
      by_cases hji : it.start.val = j
      · subst j
        simp only [line1,powers1,alloc.vec.Vec.set_val_eq,List.getElem_set_self]
        exact ⟨cl,by rw [el0,ep],by rw [el3,ep,ea]; simp only [Nat.cast_ofNat],cp,ep⟩
      · simpa only [line1,powers1,alloc.vec.Vec.set_val_eq,List.getElem_set_ne hji]
          using hpref j (by omega)
    have ep1 : absQM31 power' = absQM31 rho ^ it'.start.val := by rw [ep',ep,hs,pow_succ]
    obtain ⟨lf,cf,pf,hf,llf,lcf,lpf,ef⟩ := ih it' line1 circle1 powers1 power'
      (he'.trans he) (by omega) ll1 lc1 lp1 cp' ep1 prefix1 (by omega)
    refine ⟨lf,cf,pf,?_,llf,lcf,lpf,ef⟩
    unfold coefficients_loop at hf ⊢
    rw [loop]
    simpa only [hh,bind_ok] using hf

#print axioms secondCoefficientRow
#print axioms second_coefficients_loop
end AspisRefine
