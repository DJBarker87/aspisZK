import CompilerRowCopyValueEq25
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_forest_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

/-- The forest schedule construction returns the explicit 136-row list once its `Vec::reserve` call has
returned the (unchanged-contents) vector.  Same proof as `I2.forest_schedule_returns10`, with the reserve
equation as a hypothesis instead of the rejected `StdVecTryReserveExactRows72Success`. -/
theorem forest_schedule_of_reserve26 (platform : I1.PlatformWord64)
    (hreserve : alloc.vec.Vec.try_reserve_exact alloc.alloc.Global forestBeforeVec10 72#usize = ok (.Ok (), forestBeforeVec10)) :
    build_pool_v1_pair_forest_copy_row_schedule_v1 = ok (.Ok forestVec10) := by
  obtain ⟨pc,hcounts⟩ := endpoint_counts_total10 (alloc.vec.Vec.deref forestVec10)
    (by simpa [alloc.vec.Vec.deref,forestVec10] using forest_endpoint_safe10)
  have hforest : aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts (alloc.vec.Vec.deref forestVec10) = ok (.Ok pc) := by
    rw [forest_counts_eq_legacy10]
    exact hcounts
  have mul : Usize.wrapping_mul 3#usize POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = 72#usize := by
    apply UScalar.eq_of_val_eq
    rcases platform with hbits | hbits <;>
      simp [POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1,Usize.size,Usize.numBits,hbits]
  unfold build_pool_v1_pair_forest_copy_row_schedule_v1
  rw [legacy_schedule_returns10 platform]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  rw [stripped_legacy10 platform]
  simp only [bind_tc_eq,bind_ok]
  rw [shifted_legacy10 platform]
  simp only [lift,bind_tc_eq,bind_ok,mul]
  rw [hreserve]
  simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
  rw [forest_path_append10 platform]
  simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
  have hlen : forestVec10.val.length = 136 := forest_model_length10
  simp only [alloc.vec.Vec.len,hlen,POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1]
  try simp only [show ¬136#usize != 136#usize by decide,↓reduceIte]
  rw [hforest]
  simp [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]

/-- Per-execution form: if the schedule construction RETURNED a vector `s` (the try_reserve_exact call inside it
returned Ok ()), then `s` is the explicit 136-row list. Uses only the adopted `StdVecTryReserveExactContents`. -/
theorem forest_schedule_on_success26 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents) (s : alloc.vec.Vec PoolV1PairCopyRowLinkV1)
    (h : build_pool_v1_pair_forest_copy_row_schedule_v1 = ok (.Ok s)) : s = forestVec10 := by
  have mul : Usize.wrapping_mul 3#usize POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = 72#usize := by
    apply UScalar.eq_of_val_eq
    rcases platform with hbits | hbits <;>
      simp [POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1,Usize.size,Usize.numBits,hbits]
  have h0 := h
  unfold build_pool_v1_pair_forest_copy_row_schedule_v1 at h0
  rw [legacy_schedule_returns10 platform] at h0
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h0
  rw [stripped_legacy10 platform] at h0
  simp only [bind_tc_eq,bind_ok] at h0
  rw [shifted_legacy10 platform] at h0
  simp only [lift,bind_tc_eq,bind_ok,mul] at h0
  obtain ⟨⟨r1,out⟩,ho,h0⟩ := I1.bind_returns _ _ _ h0
  simp only [Aeneas.Std.uncurry] at h0
  cases r1 with
  | Err _ => simp at h0
  | Ok u =>
    cases u
    have e : out = forestBeforeVec10 := alloc.vec.Vec.ext out _ (contents _ _ _ _ _ _ ho)
    subst e
    have := (forest_schedule_of_reserve26 platform ho).symm.trans h
    exact (core.result.Result.Ok.inj (Result.ok_injective this)).symm

/-- Registry equals `COPY_LINKS` / `COPY_PATTERNS` (item 2).  For a successful emitted forest registry
construction, on the per-execution antecedent that the registry construction returned `ok (.Ok registry)` (allocation
failure outside the model) and the adopted contents row, which fix the forest schedule to its
explicit 136-row list, the `k`-th registry link is `LinkIs25` of the `k`-th scheduled row (the emitted
`tuple_cells` equations with the per-kind parameters) and is described by the `k`-th terminal constant
`COPY_LINKS[k]` (tag, weight code, rows, and the two `COPY_PATTERNS` entries on the sixteen limbs). -/
theorem registry_equals_copy_links26 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents)
    (registry : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) :
    registry.val.length = 136 ∧ ∀ k, k < 136 → ∃ s link e, forestModelRows10[k]? = some s ∧
      registry.val[k]? = some link ∧ copyLinks.val[k]? = some e ∧
      LinkIs25 s (u16n9 k) link ∧ LinkMatches25 e link := by
  obtain ⟨legacy,schedule,hs,hl,hlen,hslen,hpos⟩ := registry_positional24 platform registry h
  refine ⟨hlen,?_⟩
  have hsched : schedule = forestVec10 := by
    exact (forest_schedule_on_success26 platform contents schedule hs)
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

#print axioms forest_schedule_of_reserve26
#print axioms forest_schedule_on_success26
#print axioms registry_equals_copy_links26
theorem registry_ok26 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents)
    (registry : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) :
    ∀ k, k < 136 → ∃ s link e, forestModelRows10[k]? = some s ∧ registry.val[k]? = some link ∧
      copyLinks.val[k]? = some e ∧ LinkIs25 s (u16n9 k) link ∧ entryOk25 e s k = true ∧
      LinkMatches25 e link := by
  obtain ⟨hlen,hall⟩ := registry_equals_copy_links26 platform contents registry h
  intro k hk
  obtain ⟨s,link,e,hsk,hrk,hek,hl25,hm⟩ := hall k hk
  refine ⟨s,link,e,hsk,hrk,hek,hl25,?_,hm⟩
  have tab := copy_links_table25
  simp only [List.all_eq_true,List.mem_range] at tab
  have tabk := tab k hk
  have hel : copyLinks.val.length = 136 := by
    have := copyLinks.property
    simpa using this
  have hk' : k < copyLinks.val.length := by omega
  have hegt : copyLinks.val[k]? = some (copyLinks.val[k]'hk') := List.getElem?_eq_getElem hk'
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,hsk,hegt] at tabk
  simp only [Option.getD_some] at tabk
  have : e = copyLinks.val[k]'hk' := by
    rw [hegt] at hek
    exact (Option.some.inj hek).symm
  rw [this]
  exact tabk

/-- Per registry link: the terminal's pattern values and weight at a Boolean row equal the compiler's
compressed endpoint values and weight. -/
theorem link_values26 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents)
    (registry : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry))
    (trace : PoolV1PairForestTraceV1) (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (append : U64) (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (variant : CopyVariant) (hvar : VariantEq25 trace.variant variant)
    (z : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hpow : ∀ k, k < 16 → absQM31 (patternPowerTable lambda)[k]! = (absQM31 lambda)^(k+1))
    (r0 : Nat) (hr0 : r0 < 1024)
    (hopen : CopyOpen25 trace z x r0) :
    ∀ k, k < 136 → ∃ link e, registry.val[k]? = some link ∧ copyLinks.val[k]? = some e ∧
      (e.producer.row.val = r0 → baseToQ (absM31 e.tag) +
        (compressedPatternPolynomial lambda z e.producer.pattern.val).eval x =
          absQM31 (successfulValue (linkCompressRes trace link.tag link.producer lambda))) ∧
      (e.consumer.row.val = r0 → baseToQ (absM31 e.tag) +
        (compressedPatternPolynomial lambda z e.consumer.pattern.val).eval x =
          absQM31 (successfulValue (linkCompressRes trace link.tag link.consumer lambda))) ∧
      copyLinkWeight e append variant = baseToQ (absM31 (linkW trace append link)) ∧
      link.producer.row.val = e.producer.row.val ∧ link.consumer.row.val = e.consumer.row.val := by
  intro k hk
  obtain ⟨s,link,e,hsk,hrk,hek,hl25,hok,hm⟩ := registry_ok26 platform contents registry h k hk
  obtain ⟨hid,htag,hkind,hw,hprod,hcons⟩ := hl25
  obtain ⟨⟨hc1,hc2⟩,⟨h81,h82⟩,⟨hst1,hst2⟩⟩ := params25_side s
  obtain ⟨hmt,hmw,hmpr,_,hmcr,_⟩ := hm
  have hu : (u16n9 k).val < 1000 := by simp [u16n9]; omega
  have he : copyLinks[k]! = e := by
    rw [Array.getElem!_Nat_eq,List.getElem!_eq_getElem?_getD,hek]
    rfl
  have tagc : CanonM31 link.tag := by rw [htag]; exact tag_canon25 _ hu
  simp only [entryOk25,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,hprow⟩,hcrow⟩,hpp⟩,hcp⟩,hppat⟩,hcpat⟩ := hok
  refine ⟨link,e,hrk,hek,?_,?_,?_,?_,?_⟩
  · intro hr
    have hrv : (UScalar.cast .Usize s.producer_row).val = r0 := by
      rw [cast_usize_val25,← hprow]; exact hr
    have h1 := (hopen k hk).1 (params25 s).ps.val (params25 s).pc.val (params25 s).pt
      (by rw [he]; exact hppat) (by rw [he]; exact hr)
    exact side_value_eq25 platform trace hs hl lambda hlam z x hpow r0 _ hpp _ _ _ _ _ hppat hrv hr0
      hc1 h81 hst1 e.tag link.tag hmt.symm tagc h1 hprod
  · intro hr
    have hrv : (UScalar.cast .Usize s.consumer_row).val = r0 := by
      rw [cast_usize_val25,← hcrow]; exact hr
    have h1 := (hopen k hk).2 (params25 s).cs.val (params25 s).cc.val (params25 s).ct
      (by rw [he]; exact hcpat) (by rw [he]; exact hr)
    exact side_value_eq25 platform trace hs hl lambda hlam z x hpow r0 _ hcp _ _ _ _ _ hcpat hrv hr0
      hc2 h82 hst2 e.tag link.tag hmt.symm tagc h1 hcons
  · unfold copyLinkWeight
    rw [weight_corr25 e link append trace.variant variant hmw hvar]
    rfl
  · rw [hmpr]
  · rw [hmcr]

#print axioms registry_ok26
#print axioms link_values26
end I3
