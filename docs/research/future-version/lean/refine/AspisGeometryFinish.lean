import AspisGeometryGroup

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- The actual terminal branch, batch inversion and regrouping composed. -/
theorem geometry_range_finish (start : Usize) (it : core.slice.iter.Iter U32)
    (zs flat : alloc.vec.Vec aspis_core.field.M31)
    (hi : it.slice.val.length ≤ it.i) (hc : zs.val.length ≤ 22)
    (hl : flat.val.length = 5*zs.val.length)
    (cf : ∀ x ∈ flat.val, CanonM31 x) (nf : ∀ x ∈ flat.val, absM31 x ≠ 0) :
    ∃ g, aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body start it zs flat =
        Result.ok (ControlFlow.done (core.result.Result.Ok g)) ∧
      g.start = start ∧ g.line_z = zs ∧
      ∃ (lg : g.inverses.val.length = zs.val.length),
      ∀ j (hj : j < zs.val.length) (k : Fin 5),
        let v := (g.inverses.val[j]'(by omega)).val[k.val]'(by simp)
        CanonM31 v ∧ absM31 v = (absM31 (flat.val.getD (5*j+k.val) aspis_core.field.M31.ZERO))⁻¹ := by
  have hn : ¬it.i < it.slice.val.length := by omega
  by_cases he : flat.val = []
  · have hz : zs.val.length = 0 := by rw [he] at hl; simp only [List.length_nil] at hl; omega
    refine ⟨{start,inverses := alloc.vec.Vec.new _,line_z := zs},?_,rfl,rfl,?_,?_⟩
    · simp [aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body,
        core.slice.iter.IteratorSliceIter.next,hn,alloc.vec.Vec.is_empty,he]
    · simpa [alloc.vec.Vec.new] using hz.symm
    · intro j hj; omega
  · obtain ⟨inv,li,hbatch,ei⟩ := geometry_batch_nonzero_refines (alloc.vec.Vec.deref flat) (by simpa [alloc.vec.Vec.deref] using cf) (by simpa [alloc.vec.Vec.deref] using nf)
    obtain ⟨pre,prod,hpre,rest⟩ := geometry_prefix_products_refines (alloc.vec.Vec.deref flat) (by simpa [alloc.vec.Vec.deref] using cf)
    simp only [alloc.vec.Vec.deref, Slice.from_val] at li ei
    have hsuf : aspis_r1_cost_probe.verifier.batch_suffix_inverses
        (alloc.vec.Vec.deref flat) (alloc.vec.Vec.deref pre) prod = Result.ok inv := by
      rw [hpre,bind_ok] at hbatch
      exact hbatch
    obtain ⟨groups,hgroups,eg⟩ := geometry_group_refines (alloc.vec.Vec.deref inv) (alloc.vec.Vec.len zs)
      (by simpa using hc) (by simpa [alloc.vec.Vec.deref,li] using (show 5*zs.val.length ≤ flat.val.length by omega))
    have lg : groups.val.length = zs.val.length := by simp [eg,alloc.vec.Vec.deref]
    refine ⟨{start,inverses := groups,line_z := zs},?_,rfl,rfl,lg,?_⟩
    · simp [aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body,
        core.slice.iter.IteratorSliceIter.next,hn,alloc.vec.Vec.is_empty,he,hpre,hsuf,hgroups]
    · intro j hj k
      have hb : 5*j+k.val < flat.val.length := by have := k.isLt; omega
      have hbi : 5*j+k.val < inv.val.length := by simpa [alloc.vec.Vec.deref,li] using hb
      have ee : groups.val[j]'(by omega) = geometryGroupAt inv.val j := by
        simpa [eg,alloc.vec.Vec.deref] using geometry_groups_entry inv.val 0 zs.val.length j hj
      dsimp only
      rw [ee,geometry_group_entry]
      simpa [List.getD, List.getElem?_eq_getElem hbi, List.getElem?_eq_getElem hb] using ei (5*j+k.val) hb

#print axioms geometry_range_finish
end AspisRefine
