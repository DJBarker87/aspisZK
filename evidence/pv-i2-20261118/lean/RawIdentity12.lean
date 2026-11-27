import ArrayEquality12
import DigestOutput
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
theorem raw_index_read12 state out (h : raw state = ok out) :
    ∀ k, k < 8 → out[k]! = state[k]! := by
  unfold raw at h
  apply from_fn_indexed 8#usize raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (fun j x => x = state[j]!) (fun c => c = state) state out rfl ?_ h
  intro c i x c' hc hi hh
  subst c
  simp only [raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
    raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut] at hh
  obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
  cases Result.ok_injective hh
  exact ⟨index_read _ _ _ ha,rfl⟩

theorem raw_identity12 state out (h : raw state = ok out) : out=state := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp [Array.length])
  intro i hi hs
  have ib : i < 8 := by simpa [Array.length] using hi
  have read := raw_index_read12 state out h i ib
  simpa only [Array.getElem!_Nat_eq,List.getElem!_of_getElem? (List.getElem?_eq_getElem hi),
    List.getElem!_of_getElem? (List.getElem?_eq_getElem hs)] using read

#print axioms raw_identity12
end I2
