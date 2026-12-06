import I3EvaluationLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem evaluate_polynomial_exact (platform : I1.PlatformWord64)
    (poly : Array aspis_core.field.QM31 28#usize) (challenge out : aspis_core.field.QM31)
    (hc : ∀ y ∈ poly.val, CanonQM31 y) (hx : CanonQM31 challenge)
    (success : aspis_core.state_only_sumcheck.evaluate_state_only_polynomial poly challenge=ok out) :
    CanonQM31 out ∧ absQM31 out=(qpoly poly).eval (absQM31 challenge) := by
  unfold aspis_core.state_only_sumcheck.evaluate_state_only_polynomial at success
  obtain ⟨x2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨x3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨x4,h4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨prepared,hprep,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨initial,hinit,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c2,e2⟩ := returned_total (qm31_square_refines challenge hx) h2
  obtain ⟨c3,e3⟩ := returned_total (qm31_mul_refines challenge x2 hx c2) h3
  obtain ⟨c4,e4⟩ := returned_total (qm31_square_refines x2 c2) h4
  have eq3 : absQM31 x3=absQM31 challenge^3 := by rw [e3,e2]; ring
  have eq4 : absQM31 x4=absQM31 challenge^4 := by rw [e4,e2]; ring
  have hp : ∀ y ∈ (Array.make 3#usize [challenge,x2,x3]).val, CanonQM31 y := by
    simp only [Array.make_val,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    intro y hy
    rcases hy with rfl | rfl | rfl
    · exact hx
    · exact c2
    · exact c3
  have ep : ∀ i : Fin 3, absQM31 (Array.make 3#usize [challenge,x2,x3])[i.val]! =absQM31 challenge^(i.val+1) := by
    intro i
    fin_cases i <;> simp [Array.getElem!_Nat_eq,e2,eq3]
  have pp := returned_total (prepare_qm31 x4 c4) hprep
  rw [eq4] at pp
  obtain ⟨ci,ei⟩ := evaluation_block_readback platform poly _ (absQM31 challenge) 6#usize initial hc hp ep (by decide) hinit
  exact evaluation_loop_readback platform poly _ prepared (absQM31 challenge) initial out hc hp ep pp ci ei success

#print axioms evaluate_polynomial_exact
end I3
