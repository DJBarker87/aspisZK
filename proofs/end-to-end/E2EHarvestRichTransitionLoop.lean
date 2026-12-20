import E2EHarvestRichClaims
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Semantic.TransitionReturn
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_terminal
attribute [local instance] Classical.propDecidable

-- Private iterator and equality facts from AspisBlitzRustNV2Statement.
private theorem usize_size_gt_96_s2 : 96 < UScalar.size UScalarTy.Usize := by
  rw [UScalar.size_def]
  change 96 < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

private theorem range20_next_s2 (i : Usize) (hi : i.val < 20) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({ start := i, «end» := 20#usize } : core.ops.range.Range Usize) =
      .ok (some i, { start := Usize.wrapping_add i 1#usize, «end» := 20#usize }) := by
  have hw := usize_size_gt_96_s2
  have hs := core.iter.range.IteratorRange.next_UScalar_some_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) ({ start := i, «end» := 20#usize }) (by
      change i.val < (20#usize).val; scalar_tac)
  have res : ∀ {α : Type} (m : Result α) (p : α → Prop), WP.spec m p → ∃ a, m = .ok a ∧ p a := by
    intro α m p hm
    cases h : m with
    | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
    | vis e k => simp [h] at hm
    | div => simp [h] at hm
  obtain ⟨⟨o, r⟩, he, ho, hstart, hend⟩ := res _ _ hs
  subst o
  have hr : r = ({ start := Usize.wrapping_add i 1#usize, «end» := 20#usize } :
      core.ops.range.Range Usize) := by
    cases r with
    | mk rs re =>
      simp only at hstart hend
      have h1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        simp only [show (1#usize).val = 1 from by scalar_tac]
        exact Nat.mod_eq_of_lt (by omega)
      have e1 : rs = Usize.wrapping_add i 1#usize := UScalar.eq_of_val_eq (by rw [h1]; exact hstart)
      subst e1; subst hend; rfl
  simpa only [hr] using he

private theorem range20_none_s2 (i : Usize) (hi : 20 ≤ i.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({ start := i, «end» := 20#usize } : core.ops.range.Range Usize) =
      .ok (none, { start := i, «end» := 20#usize }) := by
  have hs := core.iter.range.IteratorRange.next_UScalar_none_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro a b; rfl) ({ start := i, «end» := 20#usize }) (by
      change (20#usize).val ≤ i.val; scalar_tac)
  cases h : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({ start := i, «end» := 20#usize } : core.ops.range.Range Usize) with
  | ret p =>
    simp only [h, WP.spec_ok] at hs
    rcases p with ⟨o, r⟩
    rcases hs with ⟨rfl, rfl⟩
    rfl
  | vis e k => simp [h] at hs
  | div => simp [h] at hs

private theorem spec_result_s2 {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

private theorem m31_slice_eq_s2 (a b : Slice aspis_core.field.M31) :
    core.slice.cmp.PartialEqSlice.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b (by
      intro x y
      simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bind_tc_eq])
  obtain ⟨out, he, hp⟩ := spec_result_s2 hs
  rw [he]
  cases out <;> simp_all

private theorem m31_array_eq_s2 {n : Usize} (a b : Array aspis_core.field.M31 n) :
    core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a.val = b.val)) := by
  have hs := m31_slice_eq_s2 (Array.to_slice a) (Array.to_slice b)
  simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice, Slice.eq_iff, Slice.length, Array.length, Slice.from, Slice.val,
    Data.ListN.ListN.from_to_inverse] using hs

theorem frontier_returns (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (after : PoolV1PairVerifiedAfterstateV1) (index : U64) (carry k : Usize) :
    ∃ r, validate_transition_loop ⟨k,20#usize⟩ a after index carry = .ok r := by
  by_cases lt : k.val < 20
  · have root := SemBFact_empty_root k
    rw [dite_eq_left (by omega)] at root
    obtain ⟨v,hv,_⟩ := root
    have inc : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      have hw := usize_size_gt_96_s2
      rw [Usize.wrapping_add_val_eq]
      simp only [show (1#usize).val = 1 from by scalar_tac]
      exact Nat.mod_eq_of_lt (by omega)
    have step :
        validate_transition_loop.body a after index carry ⟨k,20#usize⟩ =
          .ok (.cont ⟨Usize.wrapping_add k 1#usize,20#usize⟩) ∨
        ∃ r, validate_transition_loop.body a after index carry ⟨k,20#usize⟩ = .ok (.done r) := by
      unfold validate_transition_loop.body
      rw [range20_next_s2 k lt]
      simp! only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, lift, hv,
        array_index_at a k (by scalar_tac), array_index_at after.next_frontier k (by scalar_tac)]
      split_ifs <;> simp only [bind_ok, Aeneas.Std.uncurry,
        core.array.equality.PartialEqArray.ne,m31_array_eq_s2,bind_tc_eq]
      all_goals first | exact .inl trivial | split <;> simp
    unfold validate_transition_loop
    rw [loop.eq_1]
    rcases step with h | ⟨r,h⟩
    · rw [h]
      simp only [bind_ok]
      exact frontier_returns a after index carry (Usize.wrapping_add k 1#usize)
    · rw [h]
      simp only [bind_ok]; exact ⟨_,rfl⟩
  · unfold validate_transition_loop
    rw [loop.eq_1]
    unfold validate_transition_loop.body
    rw [range20_none_s2 k (by omega)]
    simp! only [bind_tc_eq,bind_ok]; exact ⟨_,rfl⟩
termination_by 20 - k.val
decreasing_by omega

#print axioms frontier_returns
end AspisRefine.Semantic.TransitionReturn
