import I3FromFnSelected
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem selected_opening_3_polynomial (platform : I1.PlatformWord64)
    (claims : Array aspis_core.field.QM31 84#usize) (cc : ∀ q ∈ claims.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < 84 → (p j).eval x=absQM31 claims[j]!)
    (out : Array aspis_core.field.QM31 10#usize) (success : core.array.from_fn 10#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 10 →
      absQM31 out[j]! =(p (0*28+16+j)).eval x := by
  apply from_fn_selected_polynomial platform 10#usize (by decide) 0#usize 16#usize (by decide) (by decide)
    claims cc aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 ?_ p x ep out success
  intro c i q c' hc hi hh
  subst c
  simp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,lift,bind_ok] at hh
  obtain ⟨q1,hq,hh⟩ := I1.bind_returns _ _ _ hh
  cases Result.ok_injective hh
  refine ⟨rfl,?_⟩
  simpa only [aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1,lift,bind_ok] using hq

#print axioms selected_opening_3_polynomial
end I3
