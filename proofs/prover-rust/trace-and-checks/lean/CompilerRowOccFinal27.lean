import CompilerRowOccEntry27
import CompilerRowOccSummand27
import CompilerRowAgreeCopy27
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The packed occupancy summand vanishes at every Boolean row, from the compile's occupancy rows
(`OccBank27`, a successful emitted compiler return: `I2.transfer_occ27` / `I2.withdrawal_occ27`) and the column
agreement at the used cells (`ColumnsAgreeCopy27`).  Retained: the variant join `hv` (the terminal variant is the
compile's `tr`), the lane identification `hz`. -/
theorem occupancy_summand_zero_row27 (c : I1.Compilation) (tr : Bool) (hb : OccBank27 c tr)
    (variant : SemanticVariant) (hv : variant = if tr then .PrivateTransfer else .Withdrawal)
    (columns : QColumns) (hag : ColumnsAgreeCopy27 columns c)
    (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i) (j : Nat) :
    (occupancyPackedPolynomial variant (pointHighPolynomial point) (pointLowPolynomial point) z (fun _ => 0) j).eval x = 0 := by
  have hag' := columns_agree_occ27 columns c hag
  have ez : ∀ i, i < 16 → (z i).eval x = colCell23 columns i r0 := by
    intro i hi
    rw [hz i hi, claimAt_eval23 columns point x r0 hr0 hp 0 i (by omega) (by omega), statementRow23_zero]
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine occupancy_summand_zero27 variant tr hv point z x r0 hr0 hp
    (fun j => (I2.bankWord9 c j 1017).val) (fun j => (I2.bankWord9 c j 1018).val) ?_ ?_ j
  · intro h
    refine ⟨?_, b1, b2⟩
    intro i hi
    rw [ez i (by omega), h, hag' i 1017 (Or.inl ⟨rfl, by omega⟩), baseToQ_word]
  · intro h
    refine ⟨?_, b3, b4⟩
    intro i hi
    rw [ez i (by omega), h, hag' i 1018 (Or.inr ⟨rfl, by omega⟩), baseToQ_word]

#print axioms occupancy_summand_zero_row27
end I3
