import I3ExtraSide
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
open PVSim.SourceGuard
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem extra_refines (platform : I1.PlatformWord64)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (hc : ∀ y ∈ coefficients.val, CanonQM31 y)
    (a b : aspis_core.field.QM31) (ha : CanonQM31 a) (hb : CanonQM31 b) :
    ∃ out, host_semantic.extra coefficients a b=ok out ∧ CanonQM31 out ∧
      absQM31 out=(extraSidePolynomial coefficients 0).eval (absQM31 a)+
        (extraSidePolynomial coefficients 1).eval (absQM31 b) := by
  let term : Nat → QM31Exact := fun s => (extraSidePolynomial coefficients s).eval
    (if s=0 then absQM31 a else absQM31 b)
  let Inv : aspis_core.field.QM31 × Usize → Prop := fun s => s.2.val≤2 ∧ CanonQM31 s.1 ∧
    absQM31 s.1=∑ i ∈ Finset.range s.2.val, term i
  let Post : aspis_core.field.QM31 → Prop := fun v => CanonQM31 v ∧
    absQM31 v=∑ i ∈ Finset.range 2, term i
  have step : ∀ s, Inv s → ∃ cf, host_semantic.extra_loop.body coefficients a b s.1 s.2=ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 2-t.2.val<2-s.2.val
      | .done v => Post v := by
    rintro ⟨v,s⟩ ⟨hs,cv,pv⟩
    dsimp only at hs cv pv
    by_cases hlt : s<2#usize
    · have hsv : s.val<2 := hlt
      let arg := if s=0#usize then a else b
      have carg : CanonQM31 arg := by dsimp only [arg]; split_ifs <;> assumption
      obtain ⟨y,hy,cy,py⟩ := extra_side_refines platform coefficients s hsv hc arg carg
      obtain ⟨v',hv',cv',pv'⟩ := qm31_add_refines v y cv cy
      have hnext : (Usize.wrapping_add s 1#usize).val=s.val+1 := by
        simpa only [show (1#usize).val=1 from rfl] using
          I2.wrap_add_small platform s 1#usize (by simp; omega)
      have harg : absQM31 arg=if s.val=0 then absQM31 a else absQM31 b := by
        by_cases hz : s=0#usize
        · subst s
          simp only [arg,↓reduceIte,show (0#usize).val=0 from rfl]
        · have hnv : s.val≠0 := by intro h; exact hz (UScalar.eq_of_val_eq h)
          simp only [arg,ite_eq_right hz,ite_eq_right hnv]
      refine ⟨.cont (v',Usize.wrapping_add s 1#usize),?_,?_,by dsimp only; omega⟩
      · by_cases hz : s=0#usize
        all_goals simp only [host_semantic.extra_loop.body,hlt,hz,↓reduceIte,bind_ok,lift,arg] at hy ⊢
        all_goals rw [hy,bind_ok,hv',bind_ok]
        all_goals simp only [show (0#usize)<2#usize from by decide,↓reduceIte]
      · refine ⟨by dsimp only; omega,cv',?_⟩
        dsimp only
        rw [pv',pv,py,harg,hnext,Finset.sum_range_succ]
    · have hnot : ¬s.val<2 := hlt
      have he : s.val=2 := by omega
      refine ⟨.done v,?_,cv,?_⟩
      · simp only [host_semantic.extra_loop.body,hlt,↓reduceIte]
      · simpa only [he] using pv
  obtain ⟨out,he,hpost⟩ := loop_total
    (fun s : aspis_core.field.QM31 × Usize => host_semantic.extra_loop.body coefficients a b s.1 s.2)
    Inv (fun s => 2-s.2.val) Post (by
      intro s h
      obtain ⟨cf,hcf,hv⟩ := step s h
      refine ⟨cf,hcf,?_⟩
      cases cf with
      | cont t => exact hv
      | done v => exact hv)
    (aspis_core.field.QM31.ZERO,0#usize)
    (by dsimp only [Inv]; refine ⟨by simp,qm31_zero_canon,?_⟩; simp only [absQM31_zero,show (0#usize).val=0 from rfl,Finset.range_zero,Finset.sum_empty])
  refine ⟨out,he,hpost.1,?_⟩
  simpa only [Post,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,term,Nat.one_ne_zero,↓reduceIte] using hpost.2

def extraPolynomial (coefficients : Array aspis_core.field.QM31 1024#usize)
    (a b : Polynomial QM31Exact) : Polynomial QM31Exact :=
  (extraSidePolynomial coefficients 0).comp a+(extraSidePolynomial coefficients 1).comp b

theorem extraPolynomial_degree (coefficients : Array aspis_core.field.QM31 1024#usize)
    (a b : Polynomial QM31Exact) (ha : a.natDegree≤1) (hb : b.natDegree≤1) :
    (extraPolynomial coefficients a b).natDegree≤27 := by
  have side (s : Nat) (p : Polynomial QM31Exact) (hp : p.natDegree≤1) :
      ((extraSidePolynomial coefficients s).comp p).natDegree≤27 := by
    calc
      _ ≤ (extraSidePolynomial coefficients s).natDegree*p.natDegree := Polynomial.natDegree_comp_le
      _ ≤ 27*1 := Nat.mul_le_mul (extraSidePolynomial_degree coefficients s) hp
      _ = 27 := by omega
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (side 0 a ha) (side 1 b hb))

theorem extra_polynomial (platform : I1.PlatformWord64)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (hc : ∀ y ∈ coefficients.val, CanonQM31 y)
    (a b : aspis_core.field.QM31) (ha : CanonQM31 a) (hb : CanonQM31 b)
    (p q : Polynomial QM31Exact) (x : QM31Exact)
    (hp : p.eval x=absQM31 a) (hq : q.eval x=absQM31 b) :
    ∃ out, host_semantic.extra coefficients a b=ok out ∧ CanonQM31 out ∧
      absQM31 out=(extraPolynomial coefficients p q).eval x := by
  obtain ⟨out,he,co,po⟩ := extra_refines platform coefficients hc a b ha hb
  refine ⟨out,he,co,?_⟩
  simpa only [extraPolynomial,Polynomial.eval_add,Polynomial.eval_comp,hp,hq] using po

#print axioms extra_refines
#print axioms extraPolynomial_degree
#print axioms extra_polynomial
end I3
