import CompilerRowInactive26c
import CompilerRowCopySummand26
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_prover.state_only_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Copy summand at every Boolean row, with `hcolhelp` removed.  Rows that some scheduled copy link reads:
the helper lane equals the helper entry (`hcolhelp_endpoint26`: the padding step succeeded, its guard makes the
padding zero on active rows, and every such row is active by the adopted sort / dedup / reserve rows) and
`copy_summand_zero26_closed` applies.  Every other row: the terminal active selector vanishes
(`active_zero_of_not_endpoint26`: the 64 active masks are covered by endpoint rows, by `decide`, with the adopted
`trailing_zeros` row), so the product vanishes.
Adopted rows used: `StdVecTryReserveExactContents`, `StdSortUnstableU16Adopted16Nov`, `StdVecDedupU16Adopted16Nov`,
`StdU16TrailingZerosAdopted16Nov`.  Named exclusion: allocation failure.  Per-execution antecedents: `hhelper`,
`hag`, the lane readbacks `hz` `hph`, the padding-step success `hap` with the slice join `hs4` (the slice handed
to the padding step has the helper vector's contents), `hh1` (`h1` is the converted result slice) and `hsem` (the
`semantic_columns` call), and `hvar` (the terminal's variant is the compiled trace variant; NOT derived). -/
theorem copy_summand_zero_all26 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents) (sortRow : StdSortUnstableU16Adopted16Nov)
    (dedupRow : StdVecDedupU16Adopted16Nov) (trailing : StdU16TrailingZerosAdopted16Nov)
    (c : I1.Compilation) (append : U64) (lambda chi : aspis_core.field.QM31)
    (hs : I1.BankShape c.trace.stable.c1) (hl : I1.BankShape c.trace.late)
    (hlam : CanonQM31 lambda) (hc : CanonQM31 chi) (helper : alloc.vec.Vec aspis_core.field.QM31)
    (hhelper : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      c.trace append lambda chi = ok (.Ok helper))
    (variant : CopyVariant) (hvar : VariantEq25 c.trace.variant variant)
    (columns : QColumns) (hag : CopyColumnsAgree26 columns c)
    (s4 padding s6 : Slice aspis_core.field.QM31) (hs4 : s4.val = helper.val)
    (hap : apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 padding = ok (core.result.Result.Ok (), s6))
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize) (hh1 : h1.val = s6.val)
    (hsem : host_semantic.semantic_columns c1 h1 g d = ok columns)
    (point z : Nat → Polynomial QM31Exact) (ph : Polynomial QM31Exact) (x : QM31Exact)
    (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2^(9-i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hph : ph = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 26) :
    (copyOraclePolynomial lambda (absQM31 chi) (pointHighPolynomial point) (pointLowPolynomial point) z ph
      append variant).eval x = 0 := by
  by_cases hend : ∃ y ∈ forestModelRows10, r0 = y.producer_row.val ∨ r0 = y.consumer_row.val
  · obtain ⟨y,hy,hr⟩ := hend
    have hvals : ∀ rows : alloc.vec.Vec CLRow, pool_v1_pair_forest_copy_rows_v1 c.trace append lambda = ok (.Ok rows) →
        ∀ r ∈ rows.val, RowValuesCanon r := by
      intro rows h
      obtain ⟨R',_,_,hv,_⟩ := copy_rows_vals25 platform 0 c.trace append lambda hs hl hlam rows h
      exact hv
    have hcan := copy_helper_canon26 platform c.trace append lambda chi hc helper hhelper hvals
    have hcol := hcolhelp_endpoint26 platform contents sortRow dedupRow helper hcan s4 padding s6 hs4 hap
      c1 h1 g d hh1 columns hsem y hy r0 hr
    exact copy_summand_zero26_closed platform contents c append lambda chi hs hl hlam hc helper hhelper variant hvar
      columns hag point z ph x r0 hr0 hp hz hph hcol
  · unfold copyOraclePolynomial
    rw [Polynomial.eval_mul, active_zero_of_not_endpoint26 platform trailing point x r0 hr0 hp hend, zero_mul]

#print axioms copy_summand_zero_all26
end I3
