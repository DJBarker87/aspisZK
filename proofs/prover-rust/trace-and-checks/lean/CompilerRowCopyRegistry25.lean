import CompilerRowCopyMatch25
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

/-- Numeric side conditions of the explicit forest schedule used by `link_matches25`. -/
theorem forest_rows_ok25 : ∀ s ∈ forestModelRows10,
    s.producer_row.val < 1024 ∧ s.consumer_row.val < 1024 ∧
    ((params25 s).pc.val ≤ 16 ∧ (params25 s).cc.val ≤ 16) ∧
    (((params25 s).pt = false ∨ (params25 s).pc = 8#usize) ∧
      ((params25 s).ct = false ∨ (params25 s).cc = 8#usize)) ∧
    ((params25 s).ps.val + (params25 s).pc.val ≤ 200 ∧ (params25 s).cs.val + (params25 s).cc.val ≤ 200) := by
  decide +kernel

/-- Registry equals `COPY_LINKS` / `COPY_PATTERNS` (item 2).  For a successful emitted forest registry
construction, under the two adopted-or-draft `Vec::reserve` rows that fix the forest schedule to its
explicit 136-row list, the `k`-th registry link is `LinkIs25` of the `k`-th scheduled row (the emitted
`tuple_cells` equations with the per-kind parameters) and is described by the `k`-th terminal constant
`COPY_LINKS[k]` (tag, weight code, rows, and the two `COPY_PATTERNS` entries on the sixteen limbs). -/
theorem registry_equals_copy_links25 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents) (success : StdVecTryReserveExactRows72Success)
    (registry : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) :
    registry.val.length = 136 ∧ ∀ k, k < 136 → ∃ s link e, forestModelRows10[k]? = some s ∧
      registry.val[k]? = some link ∧ copyLinks.val[k]? = some e ∧
      LinkIs25 s (u16n9 k) link ∧ LinkMatches25 e link := by
  obtain ⟨legacy,schedule,hs,hl,hlen,hslen,hpos⟩ := registry_positional24 platform registry h
  refine ⟨hlen,?_⟩
  have hsched : schedule = forestVec10 := by
    have := (forest_schedule_returns10 platform contents success).symm.trans hs
    exact (core.result.Result.Ok.inj (Result.ok_injective this)).symm
  obtain ⟨leg',hleg,himg,_⟩ := legacy_registry_is25 platform
  have hlegeq : legacy = leg' := by
    have := hl.symm.trans hleg
    exact core.result.Result.Ok.inj (Result.ok_injective this)
  subst hlegeq
  intro k hk
  obtain ⟨s,link,hsk,hrk,hfc⟩ := hpos k hk
  have hsk' : forestModelRows10[k]? = some s := by
    rw [hsched] at hsk
    exact hsk
  have hel : copyLinks.val.length = 136 := by
    have := copyLinks.property
    simpa using this
  have hk' : k < copyLinks.val.length := by omega
  have hegt : copyLinks.val[k]? = some (copyLinks.val[k]'hk') := List.getElem?_eq_getElem hk'
  have hl25 := forest_copy_link_is25 platform _ himg s (u16n9 k) link hfc
  have tab := copy_links_table25
  simp only [List.all_eq_true,List.mem_range] at tab
  have tabk := tab k hk
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,hsk',hegt] at tabk
  simp only [Option.getD_some] at tabk
  obtain ⟨hr1,hr2,hpc,h8,hst⟩ := forest_rows_ok25 s (List.mem_of_getElem? hsk')
  exact ⟨s,link,_,hsk',hrk,hegt,hl25,link_matches25 platform _ s k hk link hl25 tabk hr1 hr2 hpc h8 hst⟩

#print axioms forest_rows_ok25
#print axioms registry_equals_copy_links25
end I3
