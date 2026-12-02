import CompilerRowValueEntry22
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Branch 2 (value conservation), transfer entry: a successful emitted compiler return implies that
the emitted bank cells at rows 1014 and 1015 satisfy `z0-z1-z2=0` and `succ0-succ1-fee=0`.
Premises: `StdOptionEqU32` (draft std row, satisfying model in `I1.stdOptionEqU32_model`) and `platform`. -/
theorem value_rows_transfer22 (std : I1.StdOptionEqU32) (andThen : I1.StdFeeAndThenTransfer22) (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    absM31 (bankWord9 c 0 1014)-absM31 (bankWord9 c 1 1014)-absM31 (bankWord9 c 2 1014)=0 ∧
    absM31 (bankWord9 c 0 1015)-absM31 (bankWord9 c 1 1015)-absM31 p.fee_amount=0 := by
  obtain ⟨cin,cout,cchg,hsum,pub,anchor,hf⟩ := I1.transfer_value_conservation22 std andThen p w ctx s c h
  exact value_conservation_forest22 platform p.fee_amount _ _ _ _ _ _ _ c hf cin cout cchg hsum

theorem value_rows_withdrawal22 (std : I1.StdOptionEqU32) (andThen : I1.StdFeeAndThenWithdrawal22) (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    absM31 (bankWord9 c 0 1014)-absM31 (bankWord9 c 1 1014)-absM31 (bankWord9 c 2 1014)=0 ∧
    absM31 (bankWord9 c 0 1015)-absM31 (bankWord9 c 1 1015)-absM31 p.fee_amount=0 := by
  obtain ⟨cin,cout,cchg,hsum,pub,anchor,hf⟩ := I1.withdrawal_value_conservation22 std andThen p w ctx s c h
  exact value_conservation_forest22 platform p.fee_amount _ _ _ _ _ _ _ c hf cin cout cchg hsum

#print axioms value_rows_transfer22
#print axioms value_rows_withdrawal22
end I2
