import AspisGeometryNoWrap
import AspisAbsField

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Invalid range guard: a clean verifier Error.Query, rather than an abort. -/
theorem geometry_for_range_invalid (q : Array U32 22#usize) (s e : Usize)
    (h : s.val > e.val ∨ e.val > 22) :
    aspis_r1_cost_probe.verifier.QueryGeometry.for_range q s e =
      Result.ok (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Query) := by
  unfold aspis_r1_cost_probe.verifier.QueryGeometry.for_range
  by_cases hs : s > e
  · simp only [hs, ite_true]
  · have he : e > Slice.len (Array.to_slice q) := by
      have hlen : (Slice.len (Array.to_slice q)).val = 22 := by simp
      change (Slice.len (Array.to_slice q)).val < e.val
      have hn : ¬s.val > e.val := hs
      omega
    simp only [hs, ite_false, bind_lift, he, ite_true]

#print axioms geometry_for_range_invalid
end AspisRefine
