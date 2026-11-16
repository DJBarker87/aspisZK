import AspisSemanticPoseidonFullRound
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

private theorem packed_result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- The packed-path matrix cell is exactly the already refined source cell. -/
theorem state_packed_matrix_cell_eq (input : StateMatInput) (output limb : Usize) :
    external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) limb =
    external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) limb := by rfl

/-- The actual from_fn row of the packed-path raw matrix. -/
theorem state_packed_matrix_row (input : StateMatInput) (output : Usize) (ho : output.val<4) :
    ∃ a : Array U64 4#usize, core.array.from_fn 4#usize
        external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (input,output) = .ok a ∧
      ∀ j, (arrayAt a j).val = stateMatCell input ⟨output.val,ho⟩ j := by
  have hs := core.array.from_fn.spec 4#usize
    external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    (input,output) (fun _ g => g=(input,output))
    (fun k (r : U64) => ∃ hk : k < (4#usize).val,
      r.val = stateMatCell input ⟨output.val,ho⟩ ⟨k,hk⟩) rfl
    (by
      intro i g hi hg
      subst g
      obtain ⟨r,hr,er,br⟩ := state_external_mat4_closure input output i ho hi
      rw [← state_packed_matrix_cell_eq] at hr
      simp only [hr,WP.spec_ok,WP.uncurry']
      exact ⟨⟨hi,er⟩,True.intro⟩)
  obtain ⟨a,ha,ea⟩ := packed_result_of_spec _ _ hs
  refine ⟨a,ha,?_⟩
  intro j
  obtain ⟨hj,ej⟩ := ea j.val (by have := j.isLt; have := a.property; omega)
  exact ej

/-- The actual outer from_fn constructs all sixteen symbolic matrix cells. -/
theorem state_packed_matrix (input : StateMatInput) :
    ∃ a : Array (Array U64 4#usize) 4#usize, core.array.from_fn 4#usize
        external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644 input = .ok a ∧
      ∀ o j, (arrayAt (arrayAt a o) j).val =
        stateMatCell input ⟨o.val,by have := o.isLt; scalar_tac⟩ j := by
  have hs := core.array.from_fn.spec 4#usize
    external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
    input (fun _ g => g=input)
    (fun k (r : Array U64 4#usize) => ∃ hk : k < (4#usize).val,
      ∀ j, (arrayAt r j).val = stateMatCell input ⟨k,by scalar_tac⟩ j) rfl
    (by
      intro i g hi hg
      subst g
      obtain ⟨r,hr,er⟩ := state_packed_matrix_row input i hi
      have hc : external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut
          input i = .ok (r,input) := by
        simp only [external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut,hr,bind_ok]
      simp only [hc,WP.spec_ok,WP.uncurry']
      exact ⟨⟨hi,er⟩,True.intro⟩)
  obtain ⟨a,ha,ea⟩ := packed_result_of_spec _ _ hs
  refine ⟨a,ha,?_⟩
  intro o j
  obtain ⟨ho,eo⟩ := ea o.val (by have := o.isLt; have := a.property; omega)
  exact eo j

/-- Canonical source inputs imply the packed matrix's strict 7P bound. -/
theorem state_packed_matrix_bound (input : StateMatInput)
    (hc : ∀ k j, (arrayAt (arrayAt input k) j).val < 2147483647)
    (o : Fin 4) (j : Fin (4#usize).val) :
    stateMatCell input o j < 7*2147483647 := by
  have h0 := hc ⟨0,by scalar_tac⟩ j
  have h1 := hc ⟨1,by scalar_tac⟩ j
  have h2 := hc ⟨2,by scalar_tac⟩ j
  have h3 := hc ⟨3,by scalar_tac⟩ j
  fin_cases o <;> simp [stateMatCell,stateMat4Nat,arrayAt] at * <;> omega

#print axioms state_packed_matrix_cell_eq
#print axioms state_packed_matrix_row
#print axioms state_packed_matrix
#print axioms state_packed_matrix_bound
end AspisRefine.Semantic
