import I3FlattenPolynomial
import I3EmptyRootMap
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem flatten_selected_polynomial
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (cc : ∀ w : Fin 3, ∀ q ∈ (claims[w.val]!).val, CanonQM31 q)
    (p : Nat → Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ w l, w < 3 → l < 29 → (p w l).eval x=absQM31 (claims[w]!)[l]!)
    (out : Array aspis_core.field.QM31 84#usize)
    (success : core.array.from_fn 84#usize
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 84 →
      (flattenPolynomial p j).eval x=absQM31 out[j]! := by
  have allcc : ∀ a ∈ claims.val, ∀ q ∈ a.val, CanonQM31 q := array_all_from_read claims _ cc
  have read : ∀ j, j < 84 → CanonQM31 out[j]! ∧ (flattenPolynomial p j).eval x=absQM31 out[j]! := by
    apply I2.from_fn_indexed 84#usize
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (fun j q => CanonQM31 q ∧ (flattenPolynomial p j).eval x=absQM31 q)
      (fun c => c=claims) claims out rfl ?_ success
    intro c i q c' hc hi hh
    change i.val < 84 at hi
    subst c
    simp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut] at hh
    obtain ⟨w,hw,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨l,hl,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v,hv,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have ew : w.val=i.val/28 := I2.div_read i 28#usize w (by decide) hw
    have el : l.val=i.val%28 := I2.rem_read i 28#usize l (by decide) hl
    have ca := I1.array_index_preserves _ claims allcc w a ha
    have cv := I1.array_index_preserves CanonQM31 a ca l q hv
    have ea := I2.index_read claims w a ha
    have ev := I2.index_read a l q hv
    refine ⟨⟨cv,?_⟩,rfl⟩
    rw [ev,ea,ew,el]
    simp only [flattenPolynomial,if_pos hi]
    exact ep (i.val/28) (i.val%28) (by omega) (by omega)
  exact ⟨array_all_from_read out CanonQM31 (fun i => (read i.val i.isLt).1),fun j hj => (read j hj).2⟩

#print axioms flatten_selected_polynomial
end I3
