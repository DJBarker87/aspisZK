import AspisGeometryRange

set_option maxHeartbeats 600000

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Shared constructor/accessor join to the original five model geometry entries.
Every selected query has a checked model index, and all returned field values are canonical.
Only the caller's range obligations remain. -/
theorem geometry_for_range_model (q : Array U32 22#usize) (s e : Usize)
    (hs : s.val ≤ e.val) (he : e.val ≤ 22)
    (hq : ∀ v ∈ q.val.slice s.val e.val, v.val < 262144) :
    ∃ g, aspis_r1_cost_probe.verifier.QueryGeometry.for_range q s e =
        Result.ok (core.result.Result.Ok g) ∧ g.start = s ∧
      g.inverses.val.length = e.val-s.val ∧ g.line_z.val.length = e.val-s.val ∧
      ∀ (i : Usize), s.val ≤ i.val ∧ i.val < e.val →
        ∃ (a : GeometryArray) (u : Fin 262144),
          u.val = (q.val.getD i.val 0#u32).val ∧
          aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i = Result.ok a ∧
          (∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp)) ∧
            absM31 (a.val[k.val]'(by simp)) = (modelGeometry u k)⁻¹) ∧
          CanonM31 (g.line_z.val.getD (i.val-s.val) aspis_core.field.M31.ZERO) ∧
          absM31 (g.line_z.val.getD (i.val-s.val) aspis_core.field.M31.ZERO) =
            modelGeometry u ⟨4,by decide⟩ := by
  obtain ⟨g,hg,gs,lg,lz,eg,ez⟩ := geometry_for_range_refines q s e hs he hq
  refine ⟨g,hg,gs,lg,lz,?_⟩
  intro i hi
  have hoff : i.val-s.val < e.val-s.val := by omega
  have lqs : (q.val.slice s.val e.val).length = e.val-s.val := by
    rw [List.slice_length]
    have lq : q.val.length = 22 := by simp
    rw [lq,Nat.min_eq_right (by omega)]
  have hselected : i.val-s.val < (q.val.slice s.val e.val).length := by omega
  have eqs : (q.val.slice s.val e.val).getD (i.val-s.val) 0#u32 = q.val.getD i.val 0#u32 := by
    simp only [List.getD]
    congr 1
    rw [List.getElem?_slice]
    · congr 1; omega
    · constructor
      · simpa using he
      · omega
  have hqi : (q.val.getD i.val 0#u32).val < 262144 := by
    rw [← eqs]
    simpa [List.getD,List.getElem?_eq_getElem hselected] using
      hq _ (List.getElem_mem hselected)
  let u : Fin 262144 := ⟨(q.val.getD i.val 0#u32).val,hqi⟩
  let a := g.inverses.val[i.val-s.val]'(by omega)
  refine ⟨a,u,rfl,?_,?_,?_,?_⟩
  · rw [query_geometry_for_query_cases]
    simp [gs,hi.1,show i.val-s.val < g.inverses.val.length by omega,a]
  · intro k
    simpa only [a,eqs,geometry_query_model_valid _ hqi,u] using eg (i.val-s.val) hoff k
  · have hv := (ez (i.val-s.val) hoff).1
    simpa [List.getD,List.getElem?_eq_getElem (show i.val-s.val < g.line_z.val.length by omega)] using hv
  · have hv := (ez (i.val-s.val) hoff).2
    rw [eqs,geometry_query_model_valid _ hqi] at hv
    have ev : g.line_z.val.getD (i.val-s.val) aspis_core.field.M31.ZERO =
        g.line_z.val[i.val-s.val]'(by omega) := by
      simp [List.getD,List.getElem?_eq_getElem (show i.val-s.val < g.line_z.val.length by omega)]
    rw [ev]
    exact hv

#print axioms geometry_for_range_model
end AspisRefine
