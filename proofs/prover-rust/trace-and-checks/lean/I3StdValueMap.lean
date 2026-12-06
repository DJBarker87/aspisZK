import I3SelectorRow
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def valueRowIndices : Array Usize 3#usize := Array.make 3#usize [1008#usize,1010#usize,1012#usize]

def ValueMapRow (map : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors → Result (Array aspis_core.field.QM31 3#usize)) : Prop :=
  ∀ input out, map input=ok out → ∀ k : Fin 3,
    aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row input valueRowIndices[k.val]! =ok out[k.val]!

/-- Exact argument-determined map instance; captures only its selector argument. -/
def StdArrayMapValueSelectors19 : Prop := ValueMapRow (fun selectors =>
  core.array.Array.map
    aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (Array.make 3#usize [0#usize,2#usize,4#usize]) selectors)

def valueMapModel (input : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) : Result (Array aspis_core.field.QM31 3#usize) := do
  let q0 ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row input 1008#usize
  let q1 ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row input 1010#usize
  let q2 ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row input 1012#usize
  ok (Array.make 3#usize [q0,q1,q2])

theorem valueMapModel_satisfies : ValueMapRow valueMapModel := by
  intro input out h k
  unfold valueMapModel at h
  obtain ⟨q0,h0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q1,h1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q2,h2,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

#print axioms valueMapModel_satisfies
end I3
