import ValidJoin49ap
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

local instance : DecidableEq Family := by
  intro a b
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

theorem scheduled_path49 (s : PoolV1PairCopyRowLinkV1) (hs : s ∈ forestModelRows10)
    (hk : familyOf s.kind = .path) : ∃ side l, l < 24 ∧ s = pathScheduled9 side l := by
  have hn : ∀ r ∈ forestBeforeRows10, familyOf r.kind ≠ .path := by decide +kernel
  change s ∈ forestBeforeRows10 ++ pathRowsList9 24 at hs
  rcases List.mem_append.mp hs with h | h
  · exact False.elim (hn s h hk)
  · exact path_rows_member9 s h

/-- Enabled pairing of every literal link for a successful compilation.
ADDED table is supplied by literal_table49, independent of registry success. -/
theorem literal_pairing49 (std : StdRangeInclusiveContains) (mapRow : StdArrayMapIdentityM31)
    (platform : I1.PlatformWord64) (payment : Payment32) (c : I1.Compilation)
    (hcompile : CompileReturn32 payment c) (R : alloc.vec.Vec CLink)
    (added_table49 : LiteralTable49 R) :
    ∀ link ∈ R.val, ∀ weight,
      copy_weight link.weight c.public_statement.live_snapshot.next_pair_index c.trace.variant = ok weight →
      weight ≠ aspis_core.field.M31.ZERO → LinkEqual c.trace link := by
  have hcan : I1.CanonicalCompilation c := by
    cases payment with
    | PrivateTransfer p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact (I1.i1_target platform).1 p w ctx s c h
    | Withdrawal p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact (I1.i1_target platform).2 p w ctx s c h
  have storage : CompilationStorage c := by
    cases payment with
    | PrivateTransfer p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact transfer_storage p w ctx s c h
    | Withdrawal p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact withdrawal_storage p w ctx s c h
  have variant : VariantStorage12 c := by
    cases payment with
    | PrivateTransfer p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact transfer_variant_storage12 p w ctx s c h
    | Withdrawal p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact withdrawal_variant_storage12 p w ctx s c h
  have occupancy : OccupancyStorage12 c := by
    cases payment with
    | PrivateTransfer p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact transfer_occupancy_storage12 mapRow platform p w ctx s c h
    | Withdrawal p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact withdrawal_occupancy_storage12 mapRow platform p w ctx s c h
  have index : IndexStorage12 c := by
    cases payment with
    | PrivateTransfer p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact transfer_index_storage12 p w ctx s c h
    | Withdrawal p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact withdrawal_index_storage12 p w ctx s c h
  intro link hl weight hw hnz
  obtain ⟨k,hk,he⟩ := List.getElem_of_mem hl
  have hb : k < 136 := by rw [added_table49.1] at hk; exact hk
  obtain ⟨s,link',e,hsk,hrk,hek,hlink,hrows,hok,hm⟩ := added_table49.2 k hb
  have ee : link' = link := by rw [List.getElem?_eq_getElem hk,he] at hrk; exact (Option.some.inj hrk).symm
  subst link'
  have hs := List.mem_of_getElem? hsk
  have shapes := literal_shapes49 s hs (u16n9 k) link hlink hrows
  cases hf : familyOf link.kind with
  | carry =>
    obtain ⟨w,p,hs,hv⟩ := variant
    exact carry_link_shape49 std platform c hcan w p hs hv link hf shapes.1 weight hw hnz
  | scalar => exact scalar_link_shape49 std platform c hcan storage link hf shapes.2.1
  | value =>
    obtain ⟨w,p,hs,hv⟩ := variant
    exact value_link_shape49 std platform c hcan w p hs hv link hf shapes.2.2.1 weight hw hnz
  | occupancy =>
    obtain ⟨w,p,hs,hv,kids⟩ := occupancy
    exact occupancy_link_shape49 std platform c hcan w p hs hv kids link hf shapes.2.2.2.1 weight hw hnz
  | append =>
    obtain ⟨w,p,hs,hi⟩ := index
    exact append_link_shape49 std platform c hcan w p hs hi link hf shapes.2.2.2.2 weight hw hnz
  | path =>
    have hkind := hlink.2.2.1
    have hp := hlink.2.2.2.2.1
    have hc := hlink.2.2.2.2.2
    have hf' : familyOf s.kind = .path := by rw [← hkind]; exact hf
    obtain ⟨side,l,hl,he⟩ := scheduled_path49 s hs hf'
    subst s
    apply path_link_shape49 std platform c hcan storage side l hl link
    cases side <;> simpa only [params25,pathScheduled9,pathKind7,producerStart7,consumerStart7,consumerTweak7] using And.intro hp hc

#print axioms scheduled_path49
#print axioms literal_pairing49
end I3
