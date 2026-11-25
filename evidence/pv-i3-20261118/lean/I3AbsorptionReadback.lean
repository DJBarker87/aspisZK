import I3AbsorptionCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem absorption_lanes_polynomial (low fixed two eight nodes : aspis_core.field.QM31)
    (opening out : SixteenQ)
    (cl : CanonQM31 low) (cf : CanonQM31 fixed) (ct : CanonQM31 two) (ce : CanonQM31 eight) (cn : CanonQM31 nodes)
    (cz : ∀ q ∈ opening.val, CanonQM31 q)
    (pl pf pt pe pn : Polynomial QM31Exact) (pz : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (el : absQM31 low=pl.eval x) (ef : absQM31 fixed=pf.eval x) (et : absQM31 two=pt.eval x)
    (ee : absQM31 eight=pe.eval x) (en : absQM31 nodes=pn.eval x)
    (ez : ∀ j, j < 16 → (pz j).eval x=absQM31 opening[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal low fixed two eight nodes opening=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! = (absorptionLanePolynomial pl pf pt pe pn pz j.val).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal at success
  have read := I2.from_fn_indexed 16#usize
    aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (fun i q => CanonQM31 q ∧ absQM31 q=(absorptionLanePolynomial pl pf pt pe pn pz i).eval x)
    (fun c => c=(fixed,two,eight,nodes,low,opening)) (fixed,two,eight,nodes,low,opening) out rfl (by
      intro c i q c' hc hi hcall
      subst c
      obtain ⟨hc',cq,eq⟩ := absorption_cell_polynomial low fixed two eight nodes opening i hi cl cf ct ce cn cz
        pl pf pt pe pn pz x el ef et ee en ez q c' hcall
      exact ⟨⟨cq,eq⟩,hc'⟩) success
  refine ⟨?_,fun j => (read j.val j.isLt).2⟩
  apply array_all_from_read out CanonQM31
  exact fun j => (read j.val j.isLt).1

#print axioms absorption_lanes_polynomial
end I3
