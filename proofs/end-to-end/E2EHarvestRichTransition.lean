import E2EHarvestRichTransitionLoop
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Semantic.TransitionReturn
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_terminal
attribute [local instance] Classical.propDecidable


open aspis_statement.pool_v1.pair_tree_profile
private theorem pair_capacity_eq : POOL_V1_PAIR_CAPACITY = .ok 1048576#u64 := by
  unfold POOL_V1_PAIR_CAPACITY POOL_V1_PAIR_TREE_DEPTH
  simp [HShiftLeft.hShiftLeft, ShiftLeft.shiftLeft, UScalar.shiftLeft, BitVec.shiftLeft]
  rfl

private theorem spec_result_s2 {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

private theorem byte_slice_eq_s2 (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b =
      .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    core.cmp.PartialEqU8 a b (by
      intro x y
      simp [core.cmp.PartialEqU8,
        core.cmp.impls.PartialEqU8.eq,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bind_tc_eq])
  obtain ⟨out, he, hp⟩ := spec_result_s2 hs
  rw [he]
  cases out <;> simp_all

private theorem byte_array_eq_s2 {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      .ok (decide (a.val = b.val)) := by
  have hs := byte_slice_eq_s2 (Array.to_slice a) (Array.to_slice b)
  simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice, Slice.eq_iff, Slice.length, Array.length, Slice.from, Slice.val,
    Data.ListN.ListN.from_to_inverse] using hs


private theorem byte_ne_returns {n : Usize} (a b : Array U8 n) :
    ∃ x, core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok x := by
  simp only [core.array.equality.PartialEqArray.ne, byte_array_eq_s2, bind_tc_eq, bind_ok]
  exact ⟨_,rfl⟩

theorem transition_returns (sp : SemanticPublic) : ∃ r, validate_transition sp = .ok r := by
  obtain ⟨b,hb⟩ := byte_ne_returns sp.transition.live_snapshot.pool sp.pool
  obtain ⟨d,hd⟩ := byte_ne_returns sp.transition.live_snapshot.deployment_domain sp.deployment_domain
  obtain ⟨carry,hcarry,_⟩ := SemBFact_bounded_append_carry sp.transition.live_snapshot.next_pair_index
  obtain ⟨r,hr⟩ := frontier_returns sp.transition.live_snapshot.frontier
    sp.transition.candidate_afterstate sp.transition.live_snapshot.next_pair_index carry 0#usize
  unfold validate_transition
  simp only [hb,hd,pair_capacity_eq,bind_ok,lift,hcarry]
  split_ifs <;> try exact ⟨_,rfl⟩
  all_goals
    cases sp.transition.live_snapshot.next_pair_index.checked_add 1#u64 <;>
      simp! only [bind_tc_eq,bind_ok,uncurry,Bool.true_eq,ite_true,hr]
    all_goals first | exact ⟨_,rfl⟩ | split <;> exact ⟨_,rfl⟩

#print axioms transition_returns
end AspisRefine.Semantic.TransitionReturn
