import I3TerminalPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Arithmetic attachment of terminal_parts after its same-input composition
subcall. Canonicality and polynomial refinements of that subcall remain separate. -/
theorem terminal_parts_readback (platform : I1.PlatformWord64)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (claims : Array aspis_core.field.QM31 84#usize) (point zc : Array aspis_core.field.QM31 10#usize)
    (lambda chi theta mu comp h1 active g out : aspis_core.field.QM31)
    (c1 : Array aspis_core.field.QM31 16#usize) (mask : Array aspis_core.field.QM31 10#usize)
    (cc : CanonQM31 comp) (ch : CanonQM31 h1) (ca : CanonQM31 active) (cm : CanonQM31 mu)
    (hp : ∀ y ∈ point.val, CanonQM31 y) (hz : ∀ y ∈ zc.val, CanonQM31 y)
    (composition : aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts sp claims point lambda chi theta=
      ok (.Ok (comp,c1,mask,g,h1,active)))
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts sp claims point lambda chi theta zc mu=
      ok (.Ok (out,c1,mask,g))) :
    CanonQM31 out ∧ absQM31 out=equalityPrefix zc point 10*absQM31 comp+absQM31 mu*absQM31 h1+
      (absQM31 mu*absQM31 mu)*((1-absQM31 active)*absQM31 h1) := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts at success
  simp only [composition,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,uncurry_apply_pair] at success
  obtain ⟨eqvalue,heq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,hq3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q4,hq4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q5,hq5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q6,hq6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q7,hq7,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨original,horiginal,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  obtain ⟨ce,ee⟩ := equality_value_readback platform zc point eqvalue hz hp heq
  obtain ⟨c1',e1⟩ := returned_total (qm31_mul_refines eqvalue comp ce cc) hq1
  obtain ⟨c2',e2⟩ := returned_total (qm31_mul_refines mu h1 cm ch) hq2
  obtain ⟨c3',e3⟩ := returned_total (qm31_add_refines q1 q2 c1' c2') hq3
  obtain ⟨c4',e4⟩ := returned_total (qm31_mul_refines mu mu cm cm) hq4
  obtain ⟨c5',e5⟩ := returned_total (qm31_sub_refines _ active qm31_one_canon ca) hq5
  obtain ⟨c6',e6⟩ := returned_total (qm31_mul_refines q5 h1 c5' ch) hq6
  obtain ⟨c7',e7⟩ := returned_total (qm31_mul_refines q4 q6 c4' c6') hq7
  obtain ⟨co,eo⟩ := returned_total (qm31_add_refines q3 q7 c3' c7') horiginal
  exact ⟨co,by rw [eo,e3,e1,e2,e7,e4,e6,e5,absQM31_one,ee]⟩

#print axioms terminal_parts_readback
end I3
