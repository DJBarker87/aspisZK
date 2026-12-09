import AspisSemanticPoseidonInternalConstants
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

private theorem result_of_spec_imaps {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- The actual ordered seven-element weights `from_fn`. -/
theorem state_internal_weights_map (low : Array aspis_core.field.QM31 16#usize) :
    core.array.from_fn 7#usize interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      low = .ok (Array.make 7#usize [arrayAt low ⟨2,by scalar_tac⟩,arrayAt low ⟨3,by scalar_tac⟩,arrayAt low ⟨4,by scalar_tac⟩,arrayAt low ⟨5,by scalar_tac⟩,arrayAt low ⟨6,by scalar_tac⟩,arrayAt low ⟨7,by scalar_tac⟩,arrayAt low ⟨8,by scalar_tac⟩]) := by
  have hs := core.array.from_fn.spec 7#usize
    interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 low
    (fun _ g => g = low)
    (fun j v => ∃ hj : j < 7, v = arrayAt low ⟨j + 2, by scalar_tac⟩) rfl
    (by
      intro i g hi hg; subst g
      have hi7 : i.val < 7 := by scalar_tac
      obtain ⟨r, hr, hrv⟩ := state_internal_rows_index i hi7
      have hidx := array_index_at low r (by scalar_tac)
      simp [interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
        hr, hidx, hi7]
      exact congrArg (arrayAt low) (Fin.ext hrv))
  obtain ⟨out, he, hout⟩ := result_of_spec_imaps _ _ hs
  rw [he]
  congr 1
  apply Aeneas.Std.Array.ext _ _
  apply List.ext_getElem
  · simp [out.property, Array.make, Array.from_val]
  · intro j hj hj'
    have hj7 : j < 7 := by have := out.property; scalar_tac
    obtain ⟨_, hval⟩ := hout j (by scalar_tac)
    rw [hval]
    interval_cases j <;> rfl

/-- The actual ordered seven-element even `from_fn`. -/
theorem state_internal_even_map :
    core.array.from_fn 7#usize interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      () = .ok (Array.make 7#usize [arrayAt aspis_statement.poseidon2.INTERNAL ⟨0,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨2,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨4,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨6,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨8,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨10,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨12,by scalar_tac⟩]) := by
  have hs := core.array.from_fn.spec 7#usize
    interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31 ()
    (fun _ g => g = ())
    (fun j v => ∃ hj : j < 7, v = arrayAt aspis_statement.poseidon2.INTERNAL ⟨2 * j, by scalar_tac⟩) rfl
    (by
      intro i g hi hg; subst g
      have hi7 : i.val < 7 := by scalar_tac
      simp [state_internal_even_closure i hi7, hi7])
  obtain ⟨out, he, hout⟩ := result_of_spec_imaps _ _ hs
  rw [he]
  congr 1
  apply Aeneas.Std.Array.ext _ _
  apply List.ext_getElem
  · simp [out.property, Array.make, Array.from_val]
  · intro j hj hj'
    have hj7 : j < 7 := by have := out.property; scalar_tac
    obtain ⟨_, hval⟩ := hout j (by scalar_tac)
    rw [hval]
    interval_cases j <;> rfl

/-- The actual ordered seven-element odd `from_fn`. -/
theorem state_internal_odd_map :
    core.array.from_fn 7#usize interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      () = .ok (Array.make 7#usize [arrayAt aspis_statement.poseidon2.INTERNAL ⟨1,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨3,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨5,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨7,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨9,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨11,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨13,by scalar_tac⟩]) := by
  have hs := core.array.from_fn.spec 7#usize
    interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31 ()
    (fun _ g => g = ())
    (fun j v => ∃ hj : j < 7, v = arrayAt aspis_statement.poseidon2.INTERNAL ⟨2 * j + 1, by scalar_tac⟩) rfl
    (by
      intro i g hi hg; subst g
      have hi7 : i.val < 7 := by scalar_tac
      simp [state_internal_odd_closure i hi7, hi7])
  obtain ⟨out, he, hout⟩ := result_of_spec_imaps _ _ hs
  rw [he]
  congr 1
  apply Aeneas.Std.Array.ext _ _
  apply List.ext_getElem
  · simp [out.property, Array.make, Array.from_val]
  · intro j hj hj'
    have hj7 : j < 7 := by have := out.property; scalar_tac
    obtain ⟨_, hval⟩ := hout j (by scalar_tac)
    rw [hval]
    interval_cases j <;> rfl

#print axioms state_internal_weights_map
#print axioms state_internal_even_map
#print axioms state_internal_odd_map
end AspisRefine.Semantic
