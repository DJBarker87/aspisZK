import AspisGeometryQueryCases
import AspisGeometryJoin

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- The remaining constructor domain: any invalid selected query cleanly rejects.
Queries outside the selected range remain irrelevant. -/
theorem geometry_for_range_query_invalid (q : Array U32 22#usize) (s e : Usize)
    (hs : s.val ≤ e.val) (he : e.val ≤ 22)
    (hq : ∃ u ∈ q.val.slice s.val e.val, 262144 ≤ u.val) :
    aspis_r1_cost_probe.verifier.QueryGeometry.for_range q s e =
      Result.ok (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Query) := by
  have hb : (q.val.slice s.val e.val).length ≤ Usize.max := by
    have h := List.slice_length_le s.val e.val q.val
    have : 22 ≤ Usize.max := by scalar_tac
    have lq : q.val.length = 22 := by simp
    omega
  let qs := Slice.from (q.val.slice s.val e.val) hb
  have lqs : qs.val.length = e.val-s.val := by
    simp only [qs,Slice.from_val,List.slice_length]
    have lq : q.val.length = 22 := by simp
    rw [lq,Nat.min_eq_right (by omega)]
  have cq : qs.val.length ≤ 22 := by omega
  have hex : ∃ j, ∃ hj : j < qs.val.length, 262144 ≤ (qs.val[j]).val := by
    obtain ⟨v,hv,hb⟩ := hq
    have hv' : v ∈ qs.val := by simpa [qs] using hv
    obtain ⟨j,hj,hv⟩ := List.getElem_of_mem hv'
    exact ⟨j,hj,by simpa [hv] using hb⟩
  let bad := Nat.find hex
  obtain ⟨hbad,hv⟩ := Nat.find_spec hex
  have hpre : ∀ j (hj : j < bad), (qs.val[j]'(by omega)).val < 262144 := by
    intro j hj
    have hn := Nat.find_min hex hj
    by_contra hc
    exact hn ⟨by omega,by omega⟩
  have hg := geometry_iteration_invalid qs s cq bad hbad hv hpre 0
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (by omega) (by rfl) (by rfl)
  have hsg : ¬s > e := by change ¬e.val < s.val; omega
  have heg : ¬e > Slice.len (Array.to_slice q) := by
    change ¬(Slice.len (Array.to_slice q)).val < e.val
    simpa using (show ¬22 < e.val by omega)
  have hguard : s ≤ e ∧ e.val ≤ (Array.to_slice q).length := by simpa using And.intro hs he
  have hw := geometry_capacity_no_wrap s e hs he
  unfold aspis_r1_cost_probe.verifier.QueryGeometry.for_range
  simp only [hsg,ite_false,bind_lift,heg]
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,
    hguard,hs,he,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    alloc.vec.Vec.with_capacity,qs] at hg ⊢
  exact hg
/-- Exact constructor success domain; all remaining typed inputs cleanly reject. -/
theorem geometry_for_range_success_iff (q : Array U32 22#usize) (s e : Usize) :
    (∃ g, aspis_r1_cost_probe.verifier.QueryGeometry.for_range q s e =
      Result.ok (core.result.Result.Ok g)) ↔
    s.val ≤ e.val ∧ e.val ≤ 22 ∧
      (∀ v ∈ q.val.slice s.val e.val, v.val < 262144) := by
  constructor
  · intro ⟨g,hg⟩
    by_cases hb : s.val > e.val ∨ e.val > 22
    · rw [geometry_for_range_invalid q s e hb] at hg
      have hh := Result.ok_injective hg
      cases hh
    · have hs : s.val ≤ e.val := by omega
      have he : e.val ≤ 22 := by omega
      refine ⟨hs,he,?_⟩
      intro v hv
      by_contra hn
      have heq := geometry_for_range_query_invalid q s e hs he ⟨v,hv,by omega⟩
      rw [heq] at hg
      have hh := Result.ok_injective hg
      cases hh
  · rintro ⟨hs,he,hq⟩
    obtain ⟨g,hg,rest⟩ := geometry_for_range_refines q s e hs he hq
    exact ⟨g,hg⟩

#print axioms geometry_for_range_success_iff
#print axioms geometry_for_range_query_invalid
end AspisRefine
