import I3InitialLaneModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

abbrev InitialLaneCapture := aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure

theorem initial_lane_cell_polynomial (rate full : aspis_core.field.PreparedQm31Multiplier)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (idx : Usize) (hi : idx.val < 16)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (pr pf : Polynomial QM31Exact)
    (pz : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hr : PreparedQ rate (pr.eval x)) (hf : PreparedQ full (pf.eval x))
    (ez : ∀ j, j < 16 → (pz j).eval x=absQM31 openings.z[j]!)
    (out : aspis_core.field.QM31) (capture : InitialLaneCapture)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      (rate,openings,full) idx=ok (out,capture)) : capture=(rate,openings,full) ∧ CanonQM31 out ∧
      absQM31 out=(initialLanePolynomial pr pf pz idx.val).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut at success
  simp only [uncurry_apply_pair,aspis_statement.poseidon2.RATE] at success
  by_cases h : idx < 8#usize
  · simp only [h,ite_true] at success
    obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨value,hvalue,success⟩ := I1.bind_returns _ _ _ success
    cases Result.ok_injective success
    obtain ⟨cq,eq⟩ := selector_index_polynomial openings.z cz pz x ez idx hi q hq
    obtain ⟨co,eo⟩ := returned_total (prepared_qm31_mul rate (pr.eval x) hr q cq) hvalue
    refine ⟨rfl,co,?_⟩
    have hv : idx.val < 8 := h
    simp only [initialLanePolynomial,if_pos hv,Polynomial.eval_mul,eo,eq]
  · simp only [h,ite_false] at success
    obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨value,hvalue,success⟩ := I1.bind_returns _ _ _ success
    cases Result.ok_injective success
    obtain ⟨cq,eq⟩ := selector_index_polynomial openings.z cz pz x ez idx hi q hq
    obtain ⟨co,eo⟩ := returned_total (prepared_qm31_mul full (pf.eval x) hf q cq) hvalue
    refine ⟨rfl,co,?_⟩
    have hv : ¬idx.val < 8 := h
    simp only [initialLanePolynomial,if_neg hv,Polynomial.eval_mul,eo,eq]

#print axioms initial_lane_cell_polynomial
end I3
