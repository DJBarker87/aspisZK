import I3EvaluationBlocks
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem evaluation_loop_readback (platform : I1.PlatformWord64)
    (poly : Array aspis_core.field.QM31 28#usize) (powers : Array aspis_core.field.QM31 3#usize)
    (prepared : aspis_core.field.PreparedQm31Multiplier) (x : QM31Exact)
    (initial out : aspis_core.field.QM31)
    (hc : ∀ y ∈ poly.val, CanonQM31 y) (hp : ∀ y ∈ powers.val, CanonQM31 y)
    (ep : ∀ i : Fin 3, absQM31 powers[i.val]! =x^(i.val+1))
    (hprep : PreparedQ prepared (x^4)) (ci : CanonQM31 initial)
    (ei : absQM31 initial=evaluationBlock poly x 6)
    (success : aspis_core.state_only_sumcheck.evaluate_state_only_polynomial_loop powers prepared poly initial 6#usize=ok out) :
    CanonQM31 out ∧ absQM31 out=(qpoly poly).eval x := by
  have init : absQM31 initial*(x^4)^6+evaluationBlocks poly x 6=evaluationBlocks poly x 7 := by
    rw [ei,evaluationBlocks_succ poly x 6]
    exact add_comm _ _
  have result : CanonQM31 out ∧ absQM31 out=evaluationBlocks poly x 7 := by
    apply I1.loop_return_invariant
      (fun s => aspis_core.state_only_sumcheck.evaluate_state_only_polynomial_loop.body powers prepared poly s.1 s.2)
      (fun s => s.2.val≤6 ∧ CanonQM31 s.1 ∧
        absQM31 s.1*(x^4)^s.2.val+evaluationBlocks poly x s.2.val=evaluationBlocks poly x 7)
      (fun v => CanonQM31 v ∧ absQM31 v=evaluationBlocks poly x 7) ?_
      (initial,6#usize) (by exact ⟨by simp,ci,init⟩) out success
    rintro ⟨v,k⟩ ⟨hk,cv,ev⟩ cf hh
    dsimp only at hk cv ev
    unfold aspis_core.state_only_sumcheck.evaluate_state_only_polynomial_loop.body at hh
    by_cases hgt : k>0#usize
    · simp only [hgt,↓reduceIte,lift,bind_ok] at hh
      obtain ⟨prod,hprod,hh⟩ := I1.bind_returns _ _ _ hh
      obtain ⟨block,hblock,hh⟩ := I1.bind_returns _ _ _ hh
      obtain ⟨v',hv',hh⟩ := I1.bind_returns _ _ _ hh
      cases Result.ok_injective hh
      dsimp only
      let next := Usize.wrapping_sub k 1#usize
      have hn : next.val+1=k.val := by
        have hpos : 0<k.val := hgt
        have hsub := I2.wrap_sub_small platform k 1#usize (by simp; omega)
        change next.val=k.val-1 at hsub
        omega
      obtain ⟨cprod,eprod⟩ := returned_total (prepared_qm31_mul prepared (x^4) hprep v cv) hprod
      obtain ⟨cb,eb⟩ := evaluation_block_readback platform poly powers x next block hc hp ep (by omega) hblock
      obtain ⟨cv',ev'⟩ := returned_total (qm31_add_refines prod block cprod cb) hv'
      refine ⟨by change next.val≤6; omega,cv',?_⟩
      rw [ev',eprod,eb]
      calc
        (x^4*absQM31 v+evaluationBlock poly x next.val)*(x^4)^next.val+evaluationBlocks poly x next.val =
          absQM31 v*(x^4)^(next.val+1)+evaluationBlocks poly x (next.val+1) := by
            rw [evaluationBlocks_succ poly x next.val,pow_succ]
            ring
        _ = evaluationBlocks poly x 7 := by rw [hn]; exact ev
    · rw [ite_eq_right hgt] at hh
      cases Result.ok_injective hh
      dsimp only
      have hn : ¬k.val>0 := hgt
      have hz : k.val=0 := by omega
      exact ⟨cv,by simpa [hz,evaluationBlocks] using ev⟩
  exact ⟨result.1,result.2.trans (evaluationBlocks_qpoly poly x)⟩

#print axioms evaluation_loop_readback
end I3
