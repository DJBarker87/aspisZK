import I3FeeBundlesS7
import I3ArrayMapLawS7
import CompilerRowValueBounds22

/-! Function-level facts for the two new bundle fields.  (1) A successful emitted `validate_fee`
forces fee < 2^30, hence the fee word is a canonical M31.  (2) The partial-scale field of
`MapRows35S7` follows from the single array-map row for this emission. -/
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1

theorem validate_fee_lt30 (amount : U32) (payout : Array U8 32#usize)
    (h : payment_relation.validate_fee amount payout = ok (.Ok ())) : amount.val < 1073741824 := by
  unfold payment_relation.validate_fee at h
  simp only [I1.value_limit_eq, bind_tc_eq, bind_ok] at h
  split at h
  · simp at h
  · rename_i hn
    exact I1.value_lt30_of_not_ge amount hn

theorem fee_canon_of_validate_fee (amount : U32) (payout : Array U8 32#usize)
    (h : payment_relation.validate_fee amount payout = ok (.Ok ())) : CanonM31 amount := by
  have := validate_fee_lt30 amount payout h
  unfold CanonM31
  have hp : P = 2147483647 := by decide
  omega

/-- The array-map row of this emission discharges the partial-scale field. -/
theorem MapRows35S7.of_arrayMapProver (rows : MapRows35) (law : AspisContracts.CoreArraySliceOps.arrayMapProver) :
    MapRows35S7 := ⟨rows, partial_scale_of_arrayMapProver law⟩

#print axioms fee_canon_of_validate_fee
#print axioms MapRows35S7.of_arrayMapProver
end I3
end
