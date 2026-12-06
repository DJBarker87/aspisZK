import I3PreparedQM
import I3NativeMLE
import I3LaneCell
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
open PVSim.SourceGuard
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem mask_horner_refines (platform : I1.PlatformWord64)
    (coefficients : Array aspis_core.field.QM31 27#usize)
    (hc : ∀ y ∈ coefficients.val, CanonQM31 y)
    (prepared : aspis_core.field.PreparedQm31Multiplier) (linear : QM31Exact)
    (hp : PreparedQ prepared linear) :
    ∃ out, aspis_core.state_only_hiding.state_only_selected_mask_value_loop2 coefficients prepared
      coefficients[26]! 26#usize=ok out ∧ CanonQM31 out ∧
      absQM31 out=∑ i ∈ Finset.range 27, absQM31 coefficients[i]!*linear^i := by
  let partialSum : Nat → QM31Exact := fun k => ∑ i ∈ Finset.range k, absQM31 coefficients[i]!*linear^i
  let Inv : aspis_core.field.QM31 × Usize → Prop := fun s => s.2.val≤26 ∧ CanonQM31 s.1 ∧
    absQM31 s.1*linear^s.2.val+partialSum s.2.val=partialSum 27
  let Post : aspis_core.field.QM31 → Prop := fun v => CanonQM31 v ∧ absQM31 v=partialSum 27
  have step : ∀ s, Inv s → ∃ cf,
      aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body coefficients prepared s.1 s.2=ok cf ∧
      match cf with
      | .cont t => Inv t ∧ t.2.val<s.2.val
      | .done v => Post v := by
    rintro ⟨v,k⟩ ⟨hk,cv,pv⟩
    dsimp only at hk cv pv
    by_cases hgt : k>0#usize
    · have hpos : 0<k.val := hgt
      let idx := Usize.wrapping_sub k 1#usize
      have hi : idx.val=k.val-1 := by
        simpa only [idx,show (1#usize).val=1 from rfl] using
          I2.wrap_sub_small platform k 1#usize (by simp; omega)
      have hindex := I2.array_index_known12 coefficients idx coefficients[idx.val]!
        (by simpa only [Array.length,Array.property,show (27#usize).val=27 from rfl] using
          (show idx.val<27 by rw [hi]; omega)) rfl
      have cc := I1.array_index_preserves CanonQM31 coefficients hc idx coefficients[idx.val]! hindex
      obtain ⟨prod,hprod,cprod,eprod⟩ := prepared_qm31_mul prepared linear hp v cv
      obtain ⟨v',hv',cv',ev'⟩ := qm31_add_refines prod coefficients[idx.val]! cprod cc
      refine ⟨.cont (v',idx),?_,?_,by dsimp only; omega⟩
      · simp only [aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body,hgt,↓reduceIte,
          lift,bind_ok,idx] at hindex ⊢
        rw [hprod,bind_ok,hindex,bind_ok,hv',bind_ok]
      · refine ⟨by dsimp only; omega,cv',?_⟩
        dsimp only
        rw [ev',eprod]
        have hsucc : idx.val+1=k.val := by omega
        calc
          (linear*absQM31 v+absQM31 coefficients[idx.val]!) * linear^idx.val+partialSum idx.val =
            absQM31 v*linear^(idx.val+1)+
              (partialSum idx.val+absQM31 coefficients[idx.val]!*linear^idx.val) := by
                rw [pow_succ]
                ring
          _ = absQM31 v*linear^k.val+partialSum k.val := by
            rw [←hsucc]
            simp only [partialSum,Finset.sum_range_succ]
          _ = partialSum 27 := pv
    · have hn : ¬k.val>0 := hgt
      have he : k.val=0 := by omega
      refine ⟨.done v,?_,cv,?_⟩
      · simp only [aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body,hgt,↓reduceIte]
      · simpa only [he,pow_zero,mul_one,partialSum,Finset.range_zero,Finset.sum_empty,add_zero] using pv
  have hinit : Inv (coefficients[26]!,26#usize) := by
    dsimp only [Inv]
    refine ⟨by simp,?_,?_⟩
    · rw [Array.getElem!_Nat_eq]
      apply list_get_preserves CanonQM31 coefficients.val hc
      rw [coefficients.property]
      change 26<27
      omega
    · change absQM31 coefficients[26]!*linear^26+partialSum 26=partialSum 27
      have hsplit := Finset.sum_range_succ (fun i => absQM31 coefficients[i]!*linear^i) 26
      change partialSum 27=partialSum 26+absQM31 coefficients[26]!*linear^26 at hsplit
      rw [hsplit]
      ring
  obtain ⟨out,he,hpost⟩ := loop_total
    (fun s : aspis_core.field.QM31 × Usize =>
      aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body coefficients prepared s.1 s.2)
    Inv (fun s => s.2.val) Post (by
      intro s hs
      obtain ⟨cf,hcf,hv⟩ := step s hs
      refine ⟨cf,hcf,?_⟩
      cases cf with
      | cont t => exact hv
      | done v => exact hv)
    (coefficients[26]!,26#usize) hinit
  exact ⟨out,he,hpost⟩

def maskHornerPolynomial (coefficients : Fin 27 → Polynomial QM31Exact)
    (linear : Polynomial QM31Exact) : Polynomial QM31Exact :=
  ∑ i : Fin 27, coefficients i*linear^i.val

theorem maskHornerPolynomial_degree (coefficients : Fin 27 → Polynomial QM31Exact)
    (linear : Polynomial QM31Exact) (hc : ∀ i, (coefficients i).natDegree≤1)
    (hl : linear.natDegree≤1) : (maskHornerPolynomial coefficients linear).natDegree≤27 := by
  unfold maskHornerPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  have hp := Polynomial.natDegree_pow_le (p:=linear) (n:=i.val)
  have hm := Polynomial.natDegree_mul_le (p:=coefficients i) (q:=linear^i.val)
  have hb : i.val*linear.natDegree≤ i.val := by nlinarith
  have hiCoeff := hc i
  omega

#print axioms mask_horner_refines
#print axioms maskHornerPolynomial_degree
end I3
