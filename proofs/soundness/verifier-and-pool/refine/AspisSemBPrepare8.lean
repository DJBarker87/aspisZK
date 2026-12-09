import AspisSemBPowers
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

private theorem result_of_spec_prep8 {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

theorem semB_array8_eta {α : Type} (a : Array α 8#usize) :
    a=Array.make 8#usize [arrayAt a ⟨0,by scalar_tac⟩,arrayAt a ⟨1,by scalar_tac⟩,arrayAt a ⟨2,by scalar_tac⟩,arrayAt a ⟨3,by scalar_tac⟩,arrayAt a ⟨4,by scalar_tac⟩,arrayAt a ⟨5,by scalar_tac⟩,arrayAt a ⟨6,by scalar_tac⟩,arrayAt a ⟨7,by scalar_tac⟩] := by
  apply Aeneas.Std.Array.ext _ _
  apply List.ext_getElem
  · simp only [Array.make,Array.from_val,List.length_cons,List.length_nil]
    exact a.property
  · intro i hi hj
    have hb : i<8 := by have hlen : a.val.length=8 := a.property; omega
    interval_cases i <;> rfl

/-- The emitted `from_fn` prepares the ordered eight canonical powers. -/
theorem semB_prepare8
    (a : Array aspis_core.field.QM31 8#usize) (ha : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ p, core.array.from_fn 8#usize
        pattern_values_windowed.closure.Insts.CoreOpsFunctionFnMutTupleUsizePreparedQm31Multiplier
        a = .ok p ∧
      (∀ j, PreparedInv (arrayAt p j) (arrayAt a j)) := by
  have hs := core.array.from_fn.spec 8#usize
    pattern_values_windowed.closure.Insts.CoreOpsFunctionFnMutTupleUsizePreparedQm31Multiplier a
    (fun _ g => g = a)
    (fun j v => ∃ hj : j < (8#usize).val, PreparedInv v (arrayAt a ⟨j, hj⟩)) rfl
    (by
      intro i g hi hg; subst g
      have hidx := array_index_at a i (by scalar_tac)
      obtain ⟨pqm, hpqm, hinv⟩ := prepared_new_invariant (arrayAt a ⟨i.val, by scalar_tac⟩) (ha _)
      simp [pattern_values_windowed.closure.Insts.CoreOpsFunctionFnMutTupleUsizePreparedQm31Multiplier.call_mut,
        hidx, hpqm]
      exact ⟨by scalar_tac, hinv⟩)
  obtain ⟨p, hp, hinv⟩ := result_of_spec_prep8 _ _ hs
  refine ⟨p, hp, ?_⟩
  intro j
  obtain ⟨_, hj⟩ := hinv j.val (by have := j.isLt; scalar_tac)
  exact hj

#print axioms semB_array8_eta
#print axioms semB_prepare8
end AspisRefine.Semantic
