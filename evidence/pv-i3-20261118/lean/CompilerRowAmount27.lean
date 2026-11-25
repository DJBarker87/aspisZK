import CompilerRowOccEntry27
import CompilerRowValueRangeForest22
import CompilerRowAgreeCopy27
import CompilerRowBoolean22
import I3SemanticScalarModel
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The value auxiliary block writes the output value in lane 10 of its row 2 (row 1010). -/
theorem amount_cell27 (platform : I1.PlatformWord64) input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    bankWord9 c 10 1010 = out := by
  obtain ⟨records,hr,storage⟩ := compile_storage input out rec chg pub anchor snapshot c h
  obtain ⟨vin,vout,vchg⟩ := copy_records_values22 input out rec chg snapshot pub.asset records hr
  obtain ⟨pt,cur,left,right,hpt,_⟩ := native_readback_join platform records.w records.p _ _ _ storage
  obtain ⟨R1,R2,R3⟩ := aux_value_range22 platform c records.w records.p pt storage hpt
  have e := R2 1 (by omega)
  rw [vout] at e
  simpa [Array.getElem!_Nat_eq, Aeneas.Std.Array.make] using e

#print axioms amount_cell27
end I2

namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem withdrawalRow_val27 (platform : I1.PlatformWord64) :
    (Usize.wrapping_add (Usize.wrapping_mul 16#usize
      aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK) 2#usize).val = 1010 := by
  have hm : (Usize.wrapping_mul 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK).val = 1008 := by
    rw [I2.wrap_mul_small platform _ _ (by
      simp [aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK])]
    simp [aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK]
  rw [I2.wrap_add_small platform _ _ (by rw [hm]; simp), hm]
  simp

/-- Discharge of the withdrawal-amount cell hypothesis `hW` of `scalar_summand_zero26`: the compiler's cell
(row 1010, lane 10) holds the withdrawal amount `a` (`I2.amount_cell27`), the column agrees with it at that cell, and the
retained join `hamt` says the public statement's amount is `some a`. -/
theorem withdrawal_amount_hW27 (platform : I1.PlatformWord64)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (c : I1.Compilation) (a : U32) (hcell : I2.bankWord9 c 10 1010 = a)
    (hamt : sp.withdrawal_amount = some a)
    (columns : QColumns) (hag : ColumnsAgreeCopy27 columns c)
    (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i) :
    sp.variant = .Withdrawal → core.option.Option.is_some sp.withdrawal_amount = true →
      (semanticWithdrawalRowPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 1 →
      (z 10).eval x = baseToQ (absM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32)) := by
  intro _ _ hsel
  unfold semanticWithdrawalRowPolynomial at hsel
  rw [rowSelector_boolean point x r0 hr0 hp, withdrawalRow_val27 platform] at hsel
  have hr : r0 = 1010 := by
    by_contra hne
    rw [if_neg (fun h => hne h.symm)] at hsel
    simp at hsel
  subst hr
  rw [hz 10 (by omega), claimAt_eval23 columns point x 1010 hr0 hp 0 10 (by omega) (by omega), statementRow23_zero,
    hag 10 1010 (by unfold I2.CopyUsed27; omega), hcell, hamt]
  rfl

#print axioms withdrawalRow_val27
#print axioms withdrawal_amount_hW27
end I3
