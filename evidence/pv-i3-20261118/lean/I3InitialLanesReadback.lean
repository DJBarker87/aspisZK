import I3InitialLaneCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem initial_lanes_polynomial (rate full : aspis_core.field.PreparedQm31Multiplier)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (out : SixteenQ)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (pr pf : Polynomial QM31Exact)
    (pz : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hr : PreparedQ rate (pr.eval x)) (hf : PreparedQ full (pf.eval x))
    (ez : ∀ j, j < 16 → (pz j).eval x=absQM31 openings.z[j]!)
    (success : core.array.from_fn 16#usize
      aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (rate,openings,full)=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 16 →
      (initialLanePolynomial pr pf pz j).eval x=absQM31 out[j]! := by
  have read := I2.from_fn_indexed 16#usize
    aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (fun i q => CanonQM31 q ∧ absQM31 q=(initialLanePolynomial pr pf pz i).eval x)
    (fun c => c=(rate,openings,full)) (rate,openings,full) out rfl (by
      intro c i q c' hc hi hcall
      subst c
      obtain ⟨hc',cq,eq⟩ := initial_lane_cell_polynomial rate full openings i hi cz pr pf pz x hr hf ez q c' hcall
      exact ⟨⟨cq,eq⟩,hc'⟩) success
  refine ⟨?_,fun j hj => (read j hj).2.symm⟩
  apply array_all_from_read out CanonQM31
  exact fun j => (read j.val j.isLt).1

#print axioms initial_lanes_polynomial
end I3
