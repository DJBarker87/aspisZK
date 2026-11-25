import I3AbsorptionModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

abbrev AbsorptionCapture := aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal.closure

theorem absorption_cell_polynomial (low fixed two eight nodes : aspis_core.field.QM31)
    (opening : SixteenQ) (idx : Usize) (hi : idx.val < 16)
    (cl : CanonQM31 low) (cf : CanonQM31 fixed) (ct : CanonQM31 two) (ce : CanonQM31 eight) (cn : CanonQM31 nodes)
    (cz : ∀ q ∈ opening.val, CanonQM31 q)
    (pl pf pt pe pn : Polynomial QM31Exact) (pz : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (el : absQM31 low=pl.eval x) (ef : absQM31 fixed=pf.eval x) (et : absQM31 two=pt.eval x)
    (ee : absQM31 eight=pe.eval x) (en : absQM31 nodes=pn.eval x)
    (ez : ∀ j, j < 16 → (pz j).eval x=absQM31 opening[j]!)
    (out : aspis_core.field.QM31) (capture : AbsorptionCapture)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      (fixed,two,eight,nodes,low,opening) idx=ok (out,capture)) :
    capture=(fixed,two,eight,nodes,low,opening) ∧ CanonQM31 out ∧
      absQM31 out=(absorptionLanePolynomial pl pf pt pe pn pz idx.val).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut at success
  simp only [uncurry_apply_pair,aspis_statement.poseidon2.RATE] at success
  obtain ⟨blocks,hblocks,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨selected,hsel,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨value,hvalue,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have blockRead : CanonQM31 blocks ∧ absQM31 blocks=(absorptionBlocksPolynomial pf pt pe pn idx.val).eval x := by
    unfold absorptionBlocksPolynomial
    by_cases h2 : idx < 2#usize
    · simp only [h2,ite_true] at hblocks
      cases Result.ok_injective hblocks
      have h2v : idx.val < 2 := h2
      exact ⟨cf,by rw [if_pos h2v]; exact ef⟩
    · simp only [h2,ite_false] at hblocks
      have h2v : ¬idx.val < 2 := h2
      rw [if_neg h2v]
      by_cases h8 : idx < 8#usize
      · simp only [h8,ite_true] at hblocks
        have h8v : idx.val < 8 := h8
        rw [if_pos h8v]
        exact qm31_add_polynomial fixed two blocks cf ct pf pt x ef et hblocks
      · simp only [h8,ite_false] at hblocks
        have h8v : ¬idx.val < 8 := h8
        rw [if_neg h8v]
        obtain ⟨s0,hs0,hblocks⟩ := I1.bind_returns _ _ _ hblocks
        obtain ⟨s1,hs1,hblocks⟩ := I1.bind_returns _ _ _ hblocks
        obtain ⟨cs0,es0⟩ := qm31_add_polynomial fixed two s0 cf ct pf pt x ef et hs0
        obtain ⟨cs1,es1⟩ := qm31_add_polynomial s0 eight s1 cs0 ce (pf+pt) pe x es0 ee hs1
        exact qm31_add_polynomial s1 nodes blocks cs1 cn (pf+pt+pe) pn x es1 en hblocks
  obtain ⟨cselected,eselected⟩ := qm31_mul_polynomial low blocks selected cl blockRead.1 pl
    (absorptionBlocksPolynomial pf pt pe pn idx.val) x el blockRead.2 hsel
  obtain ⟨cq,eq⟩ := selector_index_polynomial opening cz pz x ez idx hi q hq
  obtain ⟨co,eo⟩ := qm31_mul_polynomial selected q out cselected cq _ _ x eselected eq hvalue
  exact ⟨rfl,co,eo⟩

#print axioms absorption_cell_polynomial
end I3
