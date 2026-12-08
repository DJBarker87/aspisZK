import CompilerRowTermEntry31
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_prover.state_only_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-- The two sums of the lane-26 column that the terminal's helper terms contribute to the cube sum: the whole column,
and the column off the rows of the terminal's active table. -/
def LaneSums31 (columns : QColumns) : Prop :=
  (∑ r ∈ Finset.range 1024, colCell23 columns 26 r = 0) ∧
  (∑ r ∈ Finset.range 1024,
    (if (activeRowMasks[r / 16]!).val.testBit (r % 16) = true then 0 else colCell23 columns 26 r) = 0)

/-- The forest padding step on canonical operands: field sum row by row, padding zero on every endpoint row of every
scheduled copy link, padding zero in total. -/
theorem forest_padding31 (platform : I1.PlatformWord64) (contents : StdVecTryReserveExactContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (s4 padding s6 : Slice aspis_core.field.QM31)
    (h : apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 padding = ok (core.result.Result.Ok (), s6))
    (hc1 : ∀ r, r < 1024 → CanonQM31 s4.val[r]!) (hcp : ∀ r, r < 1024 → CanonQM31 padding.val[r]!) :
    (∀ r, r < 1024 → CanonQM31 s6.val[r]! ∧ absQM31 s6.val[r]! = absQM31 s4.val[r]! + absQM31 padding.val[r]!) ∧
    (∀ r, Endpoint31 r → absQM31 padding.val[r]! = 0) ∧
    ∑ r ∈ Finset.range 1024, absQM31 padding.val[r]! = 0 := by
  unfold apply_pool_v1_pair_forest_h1_padding_mask_v1 at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  cases r
  case Err e =>
    exfalso
    simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
  case Ok active =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have hc := copy_active_rows_cover26 platform contents sortRow dedupRow active hr
    obtain ⟨a, b, c⟩ := padding_total31 platform s4 padding s6 active h hc1 hcp
    refine ⟨a, ?_, c⟩
    rintro r ⟨y, hy, hry⟩
    have hl : r < 1024 := by
      rcases hry with rfl | rfl
      · exact (forest_rows_ok25 y hy).1
      · exact (forest_rows_ok25 y hy).2.1
    have hact : active.val[r]! = true := by
      rcases hry with rfl | rfl
      · exact (hc y hy).1
      · exact (hc y hy).2
    exact b r hl hact

theorem lane_sums31 (platform : I1.PlatformWord64) (contents : StdVecTryReserveExactContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (trace : CTrace) (append : U64) (lambda chi : aspis_core.field.QM31) (hc : CanonQM31 chi)
    (hv : alloc.vec.Vec aspis_core.field.QM31)
    (hhelper : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      trace append lambda chi = ok (.Ok hv))
    (hvals : ∀ rows : alloc.vec.Vec CLRow, pool_v1_pair_forest_copy_rows_v1 trace append lambda = ok (.Ok rows) →
      ∀ r ∈ rows.val, RowValuesCanon r)
    (hsum : ∑ r ∈ Finset.range 1024, absQM31 hv.val[r]! = 0)
    (s4 padding s6 : Slice aspis_core.field.QM31) (hs4 : s4.val = hv.val)
    (hap : apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 padding = ok (core.result.Result.Ok (), s6))
    (hcp : ∀ r, r < 1024 → CanonQM31 padding.val[r]!)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize) (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (hh1 : h1.val = s6.val) (columns : QColumns)
    (hsem : host_semantic.semantic_columns c1 h1 g d = ok columns) :
    LaneSums31 columns := by
  have hcan := copy_helper_canon26 platform trace append lambda chi hc hv hhelper hvals
  have hc1 : ∀ r, r < 1024 → CanonQM31 s4.val[r]! := by
    intro r hr; rw [hs4]; exact hcan r hr
  obtain ⟨hadd, hpe, hps⟩ := forest_padding31 platform contents sortRow dedupRow s4 padding s6 hap hc1 hcp
  have cell : ∀ r, r < 1024 → colCell23 columns 26 r = absQM31 hv.val[r]! + absQM31 padding.val[r]! := by
    intro r hr
    have e1 := semantic_columns_h1_26 c1 h1 g d columns hsem
    have e2 := (hadd r hr).2
    rw [hs4] at e2
    unfold colCell23
    rw [e1, hh1]
    first
      | exact e2
      | (simp only [qm31_inhabited_coherent] at e2 ⊢; exact e2)
      | (convert e2 using 4; exact qm31_inhabited_coherent.symm)
      | (convert e2 using 3 <;> simp [qm31_inhabited_coherent])
  have key := sum_algebra31 (fun r => absQM31 hv.val[r]!) (fun r => absQM31 padding.val[r]!)
    (fun r => (activeRowMasks[r / 16]!).val.testBit (r % 16) = true) Endpoint31
    (fun r hr => table_endpoint_iff31 r hr)
    (fun r hr hne => helper_zero_off31 platform contents trace append lambda chi hc hv hhelper hvals r hr hne)
    (fun r _ he => hpe r he) hsum hps
  obtain ⟨k1, k2⟩ := key
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl (fun r hr => cell r (Finset.mem_range.mp hr))]
    exact k1
  · rw [Finset.sum_congr rfl (fun r hr => by rw [cell r (Finset.mem_range.mp hr)])]
    exact k2

#print axioms forest_padding31
#print axioms lane_sums31
end I3
