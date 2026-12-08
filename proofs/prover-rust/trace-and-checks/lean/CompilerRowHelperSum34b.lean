import CompilerRowHelperSum34
import CompilerRowTermFinal33
import I3DefaultCoherence
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open aspis_prover.state_only_hiding
set_option maxRecDepth 100000
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 600000

/-- The padded helper column `h1` of one execution is canonical (the first conjunct of `forest_padding31`). -/
theorem h1_canon34 (platform : I1.PlatformWord64) (contents : I2.StdVecTryReserveExactContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (s4 padding s6 : Slice aspis_core.field.QM31)
    (hap : apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 padding = ok (core.result.Result.Ok (), s6))
    (hc1 : ∀ r, r < 1024 → CanonQM31 s4.val[r]!) (hcp : ∀ r, r < 1024 → CanonQM31 padding.val[r]!)
    (h1 : Array aspis_core.field.QM31 1024#usize) (hh1 : h1.val = s6.val) :
    ∀ r, r < 1024 → CanonQM31 h1.val[r]! := by
  obtain ⟨hadd, _, _⟩ := forest_padding31 platform contents sortRow dedupRow s4 padding s6 hap hc1 hcp
  intro r hr
  rw [hh1]
  exact (hadd r hr).1

/-- REACHED FORM at the emitted `helper sum` sites (`build_with_helper_mode` test `state_only_copy_helper_sum !=
Some ZERO`, and `h1_total_balanced` of `prove_masked_with_attempt`): for the padded helper column `h1` of an execution whose
built columns satisfy `LaneSums31` (the execution facts), whenever the emitted total returned `o`, `o = Some ZERO`.
The boolean outcome of the test additionally needs the `Option::eq` row on `QM31` (not claimed). -/
theorem helper_sum_reached34 (platform : I1.PlatformWord64)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize) (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : QColumns) (hsem : host_semantic.semantic_columns c1 h1 g d = ok columns)
    (hls : LaneSums31 columns) (hc : ∀ r, r < 1024 → CanonQM31 h1.val[r]!)
    (o : Option aspis_core.field.QM31)
    (ho : aspis_statement.state_only_semantic.state_only_copy_helper_sum (Array.to_slice h1) = ok o) :
    o = some aspis_core.field.QM31.ZERO := by
  have e26 := semantic_columns_h1_26 c1 h1 g d columns hsem
  have hl : (Array.to_slice h1).val.length = 1024 := by
    simp [Array.to_slice]
  have hsum : ∑ r ∈ Finset.range 1024, absQM31 (Array.to_slice h1).val[r]! = 0 := by
    have h0 := hls.1
    unfold colCell23 at h0
    rw [e26] at h0
    have eh : (Array.to_slice h1).val = h1.val := by simp [Array.to_slice]
    rw [eh]
    convert h0 using 5
    exact qm31_inhabited_coherent
  apply helper_sum_site34 platform (Array.to_slice h1) _ hl hsum o ho
  intro x hx
  have hx' : x ∈ h1.val := by simpa [Array.to_slice] using hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
  have hlen : h1.val.length = 1024 := by simp
  have := hc i (by omega)
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
  simpa using this

#print axioms h1_canon34
#print axioms helper_sum_reached34
end I3
