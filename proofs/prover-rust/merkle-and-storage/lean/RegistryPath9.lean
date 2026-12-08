import ScheduleInventory9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem forest_kind9 legacy scheduled id link
    (h : forest_copy_link legacy scheduled id = ok (.Ok link)) : link.kind = scheduled.kind := by
  unfold forest_copy_link at h
  cases hk : scheduled.kind <;> simp only [path_kind,hk,lift,bind_ok,↓reduceIte] at h
  all_goals
    repeat' first
      | (solve | cases Result.ok_injective h; rfl)
      | (solve | simp only [Result.ok.injEq,reduceCtorEq] at h)
      | (simp only [lift,bind_ok] at h)
      | (obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h)
      | split at h

 theorem path_rows_count9 : (pathRowsList9 24).length = 72 := by decide

 theorem path_rows_member9 x (hx : x ∈ pathRowsList9 24) :
    ∃ side l, l < 24 ∧ x = pathScheduled9 side l := by
  simp only [pathRowsList9,List.mem_flatMap,List.mem_range] at hx
  obtain ⟨l,hl,hx⟩ := hx
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
  rcases hx with h | h | h
  · exact ⟨.current,l,hl,h⟩
  · exact ⟨.left,l,hl,h⟩
  · exact ⟨.right,l,hl,h⟩

 theorem registry_path_inventory9 (std : StdVecTryReserveExactContents)
    (platform : I1.PlatformWord64) registry
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) link
    (hl : link ∈ registry.val) (hk : familyOf link.kind = .path) :
    ∃ legacy side level id, level < 24 ∧
      forest_copy_link legacy (pathScheduled9 side level) id = ok (.Ok link) := by
  obtain ⟨legacy,schedule,hs,origins⟩ := registry_origins8 registry h
  obtain ⟨scheduled,hm,id,hc⟩ := origins link hl
  have eqk := forest_kind9 _ _ _ _ hc
  obtain ⟨initial,hn,he⟩ := schedule_path_inventory9 std platform schedule hs
  rw [he] at hm
  rcases List.mem_append.mp hm with hi | hp
  · exact False.elim (hn scheduled hi (eqk ▸ hk))
  · obtain ⟨side,level,hb,eq⟩ := path_rows_member9 scheduled hp
    subst scheduled
    exact ⟨_,side,level,id,hb,hc⟩

#print axioms forest_kind9
#print axioms path_rows_count9
#print axioms registry_path_inventory9
end I2
