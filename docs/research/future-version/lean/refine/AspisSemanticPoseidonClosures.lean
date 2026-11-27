import AspisSemanticPoseidonSums
import AspisSemanticPoseidonZero
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.state_only_poseidon

private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- Exact emitted full raw-limb closure and its reducer domain. -/
theorem state_internal_full_closure (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (i : Usize) (hi : i.val < 4)
    (ha : ∀ j, (arrayAt a j).val ≤ 15*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ r, internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut (a,xs) i = .ok (r,(a,xs)) ∧
      r.val = (arrayAt a ⟨i.val,by scalar_tac⟩).val + (arrayAt xs ⟨i.val,by scalar_tac⟩).val ∧ r.val < 2^62 := by
  let j : Fin (4#usize).val := ⟨i.val,by scalar_tac⟩
  refine ⟨U64.wrapping_add (arrayAt a j) (core.convert.num.FromU64U32.from (arrayAt xs j)),?_,?_⟩
  · dsimp only [internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,internal_linear_lazy.closure,internal_linear_lazy.closure_1]
    simp only [uncurry,array_index_at a i (by scalar_tac),array_index_at xs i (by scalar_tac),lift,bind_ok]
    rfl
  · have h := state_internal_sum_bound (arrayAt a j) (arrayAt xs j) 15 (by decide) (ha j) (hx j)
    refine ⟨h.1,?_⟩
    rw [h.1]; have := h.2; omega

/-- Execute the real from_fn implementation for the full raw vector. -/
theorem state_internal_full_array (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (ha : ∀ j, (arrayAt a j).val ≤ 15*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ b : Array U64 4#usize, core.array.from_fn 4#usize internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (a,xs) = .ok b ∧
      (∀ j, (arrayAt b j).val = (arrayAt a j).val + (arrayAt xs j).val) ∧
      (∀ j, (arrayAt b j).val < 2^62) := by
  have hs := core.array.from_fn.spec 4#usize internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (a,xs)
    (fun _ g => g=(a,xs))
    (fun k (r : U64) => ∃ hk : k < (4#usize).val,
      r.val = (arrayAt a ⟨k,hk⟩).val + (arrayAt xs ⟨k,hk⟩).val ∧ r.val < 2^62) rfl
    (by
      intro i g hi hg
      subst g
      obtain ⟨r,hr,er,br⟩ := state_internal_full_closure a xs i hi ha hx
      simp only [hr,WP.spec_ok,WP.uncurry']
      exact ⟨⟨hi,er,br⟩,True.intro⟩)
  obtain ⟨b,hb,eb⟩ := result_of_spec _ _ hs
  refine ⟨b,hb,?_,?_⟩
  · intro j; obtain ⟨hj,ej,bj⟩ := eb j.val (by have := j.isLt; have := b.property; omega)
    exact ej
  · intro j; obtain ⟨hj,ej,bj⟩ := eb j.val (by have := j.isLt; have := b.property; omega)
    exact bj

/-- Exact emitted zero raw-limb closure and its reducer domain. -/
theorem state_internal_zero_closure (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (i : Usize) (hi : i.val < 4)
    (ha : ∀ j, (arrayAt a j).val ≤ 15*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ r, internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut (a,xs) i = .ok (r,(a,xs)) ∧
      r.val = (arrayAt a ⟨i.val,by scalar_tac⟩).val + 2147483647 - (arrayAt xs ⟨i.val,by scalar_tac⟩).val ∧ r.val < 2^62 := by
  let j : Fin (4#usize).val := ⟨i.val,by scalar_tac⟩
  refine ⟨U64.wrapping_sub (U64.wrapping_add (arrayAt a j) (core.convert.num.FromU64U32.from aspis_core.field.P)) (core.convert.num.FromU64U32.from (arrayAt xs j)),?_,?_⟩
  · dsimp only [internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,internal_linear_lazy.closure,internal_linear_lazy.closure_1]
    simp only [uncurry,array_index_at a i (by scalar_tac),array_index_at xs i (by scalar_tac),lift,bind_ok]
    rfl
  · have h := state_internal_zero_bound (arrayAt a j) (arrayAt xs j) (ha j) (hx j)
    exact ⟨h.2.1,by rw [h.2.1]; exact h.2.2⟩

/-- Execute the real from_fn implementation for the zero raw vector. -/
theorem state_internal_zero_array (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (ha : ∀ j, (arrayAt a j).val ≤ 15*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ b : Array U64 4#usize, core.array.from_fn 4#usize internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (a,xs) = .ok b ∧
      (∀ j, (arrayAt b j).val = (arrayAt a j).val + 2147483647 - (arrayAt xs j).val) ∧
      (∀ j, (arrayAt b j).val < 2^62) := by
  have hs := core.array.from_fn.spec 4#usize internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (a,xs)
    (fun _ g => g=(a,xs))
    (fun k (r : U64) => ∃ hk : k < (4#usize).val,
      r.val = (arrayAt a ⟨k,hk⟩).val + 2147483647 - (arrayAt xs ⟨k,hk⟩).val ∧ r.val < 2^62) rfl
    (by
      intro i g hi hg
      subst g
      obtain ⟨r,hr,er,br⟩ := state_internal_zero_closure a xs i hi ha hx
      simp only [hr,WP.spec_ok,WP.uncurry']
      exact ⟨⟨hi,er,br⟩,True.intro⟩)
  obtain ⟨b,hb,eb⟩ := result_of_spec _ _ hs
  refine ⟨b,hb,?_,?_⟩
  · intro j; obtain ⟨hj,ej,bj⟩ := eb j.val (by have := j.isLt; have := b.property; omega)
    exact ej
  · intro j; obtain ⟨hj,ej,bj⟩ := eb j.val (by have := j.isLt; have := b.property; omega)
    exact bj

/-- The nonzero-lane closure uses the matching model diagonal, with exact
subtraction, shift and addition on every in-bounds index. -/
theorem state_internal_diagonal_closure (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (lane i : Usize) (hl : 1 ≤ lane.val) (hb : lane.val < 16) (hi : i.val < 4)
    (ha : ∀ j, (arrayAt a j).val ≤ 16*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ r, internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
        (a,xs,lane) i = .ok (r,(a,xs,lane)) ∧
      r.val = (arrayAt a ⟨i.val,by scalar_tac⟩).val +
        (arrayAt xs ⟨i.val,by scalar_tac⟩).val *
          2^(R0P.poseidonInternalShifts ⟨lane.val-1,by omega⟩) ∧ r.val < 2^62 := by
  have hd : (Usize.wrapping_sub lane 1#usize).val = lane.val-1 := by
    simpa only [show (1#usize).val=1 from by scalar_tac] using
      usize_sub_no_wrap lane 1#usize (by scalar_tac)
  obtain ⟨s,hs,es,bs⟩ := state_internal_shifts (Usize.wrapping_sub lane 1#usize) (by omega)
  let j : Fin (4#usize).val := ⟨i.val,by scalar_tac⟩
  let shift := core.convert.num.FromU32U8.from s
  have ev : shift.val = s.val := core.convert.num.FromU32U8.from_val_eq s
  let r := U64.wrapping_add (arrayAt a j)
    (U64.wrapping_shl (core.convert.num.FromU64U32.from (arrayAt xs j)) shift)
  have he := state_internal_diagonal_bound (arrayAt a j) (arrayAt xs j) shift
    (ha j) (hx j) (by rw [ev]; exact bs)
  refine ⟨r,?_,?_,?_⟩
  · dsimp only [internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,internal_linear_lazy.closure_2]
    simp only [uncurry,array_index_at a i (by scalar_tac),array_index_at xs i (by scalar_tac),
      lift,bind_ok,hs]
    rfl
  · simpa only [r,ev,es,hd] using he.2.1
  · dsimp only [r]; rw [he.2.1]; exact he.2.2

/-- The complete emitted diagonal raw vector, before reduction. -/
theorem state_internal_diagonal_array (a : Array U64 4#usize) (xs : Array U32 4#usize)
    (lane : Usize) (hl : 1 ≤ lane.val) (hb : lane.val < 16)
    (ha : ∀ j, (arrayAt a j).val ≤ 16*2147483646)
    (hx : ∀ j, (arrayAt xs j).val < 2147483647) :
    ∃ b : Array U64 4#usize, core.array.from_fn 4#usize
        internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (a,xs,lane) = .ok b ∧
      (∀ j, (arrayAt b j).val = (arrayAt a j).val + (arrayAt xs j).val *
        2^(R0P.poseidonInternalShifts ⟨lane.val-1,by omega⟩)) ∧
      (∀ j, (arrayAt b j).val < 2^62) := by
  have hs := core.array.from_fn.spec 4#usize
    internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (a,xs,lane)
    (fun _ g => g=(a,xs,lane))
    (fun k (r : U64) => ∃ hk : k < (4#usize).val,
      r.val = (arrayAt a ⟨k,hk⟩).val + (arrayAt xs ⟨k,hk⟩).val *
        2^(R0P.poseidonInternalShifts ⟨lane.val-1,by omega⟩) ∧ r.val < 2^62) rfl
    (by
      intro i g hi hg
      subst g
      obtain ⟨r,hr,er,br⟩ := state_internal_diagonal_closure a xs lane i hl hb hi ha hx
      simp only [hr,WP.spec_ok,WP.uncurry']
      exact ⟨⟨hi,er,br⟩,True.intro⟩)
  obtain ⟨b,hb,eb⟩ := result_of_spec _ _ hs
  refine ⟨b,hb,?_,?_⟩
  · intro j; obtain ⟨hj,ej,bj⟩ := eb j.val (by have := j.isLt; have := b.property; omega)
    exact ej
  · intro j; obtain ⟨hj,ej,bj⟩ := eb j.val (by have := j.isLt; have := b.property; omega)
    exact bj

#print axioms state_internal_diagonal_closure
#print axioms state_internal_diagonal_array
#print axioms state_internal_full_closure
#print axioms state_internal_zero_closure
#print axioms state_internal_full_array
#print axioms state_internal_zero_array
end AspisRefine.Semantic
