import AspisGeometryIteration
import AspisGeometryEmpty

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Caller domain: ordered range within the array, and each selected fibre index in range.
No nonzero or canonicality hypothesis is required. -/
theorem geometry_for_range_refines (q : Array U32 22#usize) (s e : Usize)
    (hs : s.val ≤ e.val) (he : e.val ≤ 22)
    (hq : ∀ u ∈ q.val.slice s.val e.val, u.val < 262144) :
    ∃ g, aspis_r1_cost_probe.verifier.QueryGeometry.for_range q s e =
        Result.ok (core.result.Result.Ok g) ∧ g.start = s ∧
      ∃ (lg : g.inverses.val.length = e.val-s.val) (lz : g.line_z.val.length = e.val-s.val),
      (∀ j (hj : j < e.val-s.val) (k : Fin 5),
        let v := (g.inverses.val[j]'(by omega)).val[k.val]'(by simp)
        CanonM31 v ∧ absM31 v = (geometryQueryModel ((q.val.slice s.val e.val).getD j 0#u32) k)⁻¹) ∧
      (∀ j (hj : j < e.val-s.val),
        CanonM31 (g.line_z.val[j]'(by omega)) ∧
        absM31 (g.line_z.val[j]'(by omega)) =
          geometryQueryModel ((q.val.slice s.val e.val).getD j 0#u32) ⟨4,by decide⟩) := by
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
  obtain ⟨g,hg,gs,lg,lz,eg,ez⟩ := geometry_iteration_refines qs s
    (by simpa [qs] using hq) cq 0 (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
    (by omega) (by rfl) (by rfl) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) (by omega) (by omega)
  refine ⟨g,?_,gs,lg.trans lqs,lz.trans lqs,?_,?_⟩
  · have hsg : ¬s > e := by change ¬e.val < s.val; omega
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
  · intro j hj k
    simpa only [qs,Slice.from_val] using eg j (by omega) k
  · intro j hj
    simpa only [qs,Slice.from_val] using ez j (by omega)

/-- The emitted accessor joined to the model for every selected query position.
The denominator nonzero facts are discharged inside the constructor proof. -/
theorem geometry_for_query_refines (q : Array U32 22#usize) (s e i : Usize)
    (hs : s.val ≤ e.val) (he : e.val ≤ 22)
    (hq : ∀ u ∈ q.val.slice s.val e.val, u.val < 262144)
    (hi : s.val ≤ i.val ∧ i.val < e.val) :
    ∃ g a, aspis_r1_cost_probe.verifier.QueryGeometry.for_range q s e =
        Result.ok (core.result.Result.Ok g) ∧
      aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i = Result.ok a ∧
      ∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp)) ∧
        absM31 (a.val[k.val]'(by simp)) =
          (geometryQueryModel (q.val.getD i.val 0#u32) k)⁻¹ := by
  obtain ⟨g,hg,gs,lg,lz,eg,ez⟩ := geometry_for_range_refines q s e hs he hq
  have hj : i.val-s.val < g.inverses.val.length := by omega
  let a := g.inverses.val[i.val-s.val]
  refine ⟨g,a,hg,?_,?_⟩
  · rw [query_geometry_for_query_cases]
    simp [gs,hi.1,hj,a]
  · intro k
    have ev := eg (i.val-s.val) (by omega) k
    have eqs : (q.val.slice s.val e.val).getD (i.val-s.val) 0#u32 = q.val.getD i.val 0#u32 := by
      simp only [List.getD]
      congr 1
      rw [List.getElem?_slice]
      · congr 1; omega
      · constructor
        · simpa using he
        · omega
    simpa only [a,eqs] using ev

#print axioms geometry_for_range_refines
#print axioms geometry_for_query_refines
end AspisRefine
