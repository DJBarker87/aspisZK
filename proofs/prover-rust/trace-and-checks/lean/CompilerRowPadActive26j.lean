import CompilerRowPadActive26i
import CompilerRowCopyHelperV1_22
import CompilerRowCopyHelper26
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_prover.state_only_hiding
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Every entry of a successfully built copy helper is canonical (same preamble as `copy_helper_v1_rows`). -/
theorem copy_helper_canon26 (platform : I1.PlatformWord64) (trace : CTrace) (append : U64)
    (lambda chi : aspis_core.field.QM31) (hc : CanonQM31 chi) (helper : alloc.vec.Vec aspis_core.field.QM31)
    (success : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      trace append lambda chi=ok (.Ok helper))
    (hvals : ∀ rows : alloc.vec.Vec CLRow, pool_v1_pair_forest_copy_rows_v1 trace append lambda=ok (.Ok rows) →
      ∀ r ∈ rows.val, RowValuesCanon r) :
    ∀ r, r < 1024 → CanonQM31 helper.val[r]! := by
  obtain ⟨rows,hrows,hbuild⟩ := copy_helper_v1_unfold trace append lambda chi helper success
  obtain ⟨R,hR,hRlen,hlen,hcan,hsum⟩ := copy_rows_v1_sums platform (absQM31 chi) trace append lambda rows hrows
  have hlen' : (alloc.vec.Vec.deref rows).val.length=1024 := by rw [vec_deref_val]; exact hlen
  have hok := build_copy_logup_helper_rows (alloc.vec.Vec.deref rows) chi 1024 (by omega) hlen' helper hbuild
  intro r hr
  have hmem : rows.val[r]! ∈ rows.val := by
    simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : r<rows.val.length),
      Option.getD_some] using List.getElem_mem (by omega : r<rows.val.length)
  obtain ⟨hcp,hcc⟩ := hcan _ hmem
  obtain ⟨hvp,hvc⟩ := hvals rows hrows _ hmem
  let u : Usize := Usize.ofNatCore r (by scalar_tac)
  have hu : u.val=r := by simp [u]
  obtain ⟨out,hout,hget⟩ := hok.2 u (by omega)
  rw [hu] at hout hget
  have hrow : (alloc.vec.Vec.deref rows).val[r]! = rows.val[r]! := by rw [vec_deref_val]
  rw [hrow] at hout
  obtain ⟨hco,_⟩ := copy_logup_helper_row_readback _ u chi out hvp hvc hcp hcc hc hout
  rw [hget]; exact hco

/-- `hcolhelp` on the endpoint rows of the scheduled copy links: the helper lane (lane 26 of
`semantic_columns`, which is the masked `h1` array) holds the helper entry, as a field element.
Per-execution wiring (the emitted straight-line code of `build_with_helper_mode`): `hs4` the slice handed to the
padding step has the contents of the helper vector, `hap` the padding step returned success, `hh1` the array
`h1` is the converted result slice, `hsem` the `semantic_columns` call. -/
theorem hcolhelp_endpoint26 (platform : I1.PlatformWord64) (contents : StdVecTryReserveExactContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (helper : alloc.vec.Vec aspis_core.field.QM31) (hcan : ∀ r, r < 1024 → CanonQM31 helper.val[r]!)
    (s4 padding s6 : Slice aspis_core.field.QM31) (hs4 : s4.val = helper.val)
    (hap : apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 padding = ok (core.result.Result.Ok (), s6))
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize) (hh1 : h1.val = s6.val)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hsem : host_semantic.semantic_columns c1 h1 g d = ok columns) :
    ∀ x ∈ forestModelRows10, ∀ r, (r = x.producer_row.val ∨ r = x.consumer_row.val) →
      colCell23 columns 26 r = absQM31 helper.val[r]! := by
  intro x hx r hr
  have hl : r < 1024 := by
    rcases hr with rfl | rfl
    · exact (forest_rows_ok25 x hx).1
    · exact (forest_rows_ok25 x hx).2.1
  have e1 := semantic_columns_h1_26 c1 h1 g d columns hsem
  have e2 := h1_padding_active26 platform contents sortRow dedupRow s4 padding s6 hap x hx r hr
    (by rw [hs4]; exact hcan r hl)
  unfold colCell23
  rw [e1,hh1]
  rw [qm31_inhabited_coherent] at e2
  exact e2.trans (by rw [hs4]; rw [qm31_inhabited_coherent])
end I3
