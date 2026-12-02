import CompilerRowPartialBound22S7
import CompilerRowPartialRows22S7
import CompilerRowValueRows22
import CompilerRowValueBounds22

noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_forest_copy_builder aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false

/-- The partial block of the postwriter bank, for a successful transfer compile. -/
theorem partial_rows_transfer22 (std : I1.StdOptionEqU32) (andThen : I1.StdFeeAndThenTransfer22)
    (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    PartialRows22 c := by
  obtain ⟨cin,cout,cchg,hsum,pub,anchor,hf⟩ := I1.transfer_value_conservation22 std andThen p w ctx s c h
  obtain ⟨hin,_,_⟩ := I1.transfer_value_lt30_22 p w ctx s c h
  have hlt := partial_bound_forest22 platform p.fee_amount _ _ _ _ _ _ _ c hf cin cout cchg hsum hin
  exact partial_rows22 platform c (compile_storage_exists _ _ _ _ _ _ _ c hf) hlt

theorem partial_rows_withdrawal22 (std : I1.StdOptionEqU32) (andThen : I1.StdFeeAndThenWithdrawal22)
    (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    PartialRows22 c := by
  obtain ⟨cin,cout,cchg,hsum,pub,anchor,hf⟩ := I1.withdrawal_value_conservation22 std andThen p w ctx s c h
  obtain ⟨hin,_,_⟩ := I1.withdrawal_value_lt30_22 p w ctx s c h
  have hlt := partial_bound_forest22 platform p.fee_amount _ _ _ _ _ _ _ c hf cin cout cchg hsum hin
  exact partial_rows22 platform c (compile_storage_exists _ _ _ _ _ _ _ c hf) hlt

#print axioms partial_rows_transfer22
#print axioms partial_rows_withdrawal22
end I2
end
