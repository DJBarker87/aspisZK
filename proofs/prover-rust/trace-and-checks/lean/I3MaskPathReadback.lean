import I3MaskPathPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem mask_path_readback
    (values : Array aspis_core.field.QM31 16#usize) (mask : U16) (complement : Bool)
    (initial out : aspis_core.field.QM31) (hv : ∀ q ∈ values.val, CanonQM31 q) (ci : CanonQM31 initial)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, (p i).eval x=absQM31 values[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop values mask complement initial=ok out) :
    CanonQM31 out ∧ absQM31 out=absQM31 initial+(maskPathPolynomial p complement mask).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop.body values complement s.1 s.2)
    (fun s => CanonQM31 s.2 ∧ absQM31 s.2+(maskPathPolynomial p complement s.1).eval x=
      absQM31 initial+(maskPathPolynomial p complement mask).eval x)
    (fun q => CanonQM31 q ∧ absQM31 q=absQM31 initial+(maskPathPolynomial p complement mask).eval x) ?_
    (mask,initial) ⟨ci,rfl⟩ out success
  rintro ⟨current,sum⟩ ⟨cs,es⟩ cf hh
  dsimp only at cs es
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop.body at hh
  by_cases hm : current=0#u16
  · have cond : (current != 0#u16)=false := by simp [hm]
    simp only [cond,Bool.false_eq_true,↓reduceIte] at hh
    cases Result.ok_injective hh
    refine ⟨cs,?_⟩
    rw [hm] at es
    rw [maskPathPolynomial,dif_pos rfl,Polynomial.eval_zero,add_zero] at es
    exact es
  · have cond : (current != 0#u16)=true := by simp [hm]
    simp only [cond,↓reduceIte,lift,bind_ok] at hh
    obtain ⟨index,hindex,hh⟩ := I1.bind_returns _ _ _ hh
    have eindex := successfulValue_eq _ index hindex
    obtain ⟨sum1,hsum1,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    cases complement with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at hsum1
      obtain ⟨q,hq,hsum1⟩ := I1.bind_returns _ _ _ hsum1
      have cq := I1.array_index_preserves CanonQM31 values hv _ q hq
      obtain ⟨cs1,es1⟩ := returned_total (qm31_add_refines sum q cs cq) hsum1
      dsimp only
      refine ⟨cs1,?_⟩
      rw [maskPathPolynomial,dif_neg hm] at es
      simp only [Bool.false_eq_true,↓reduceIte,eindex,Polynomial.eval_add,ep] at es
      rw [es1,I2.index_read values _ q hq]
      exact (add_assoc _ _ _).trans es
    | true =>
      simp only [↓reduceIte] at hsum1
      obtain ⟨q,hq,hsum1⟩ := I1.bind_returns _ _ _ hsum1
      have cq := I1.array_index_preserves CanonQM31 values hv _ q hq
      obtain ⟨cs1,es1⟩ := returned_total (qm31_sub_refines sum q cs cq) hsum1
      dsimp only
      refine ⟨cs1,?_⟩
      rw [maskPathPolynomial,dif_neg hm] at es
      simp only [↓reduceIte,eindex,Polynomial.eval_add,Polynomial.eval_neg,ep] at es
      rw [es1,I2.index_read values _ q hq]
      simpa only [sub_eq_add_neg,add_assoc,maskTail] using es

#print axioms mask_path_readback
end I3
