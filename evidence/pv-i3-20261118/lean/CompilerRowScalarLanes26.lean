import CompilerRowScalarBank26
import CompilerRowPathSummand26
import I3SemanticScalarModel
import CompilerRowBoolean22
import CompilerRowPoseidonColumnsAgree25
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem assetRow_val26 (platform : I1.PlatformWord64) (b : Usize) (hb : b.val ≤ 40) :
    (Usize.wrapping_add (Usize.wrapping_mul b 16#usize) 12#usize).val = b.val * 16 + 12 := by
  have h1 := I2.wrap_mul_small platform b 16#usize (by simp; omega)
  have h2 := I2.wrap_add_small platform (Usize.wrapping_mul b 16#usize) 12#usize (by rw [h1]; simp; omega)
  rw [h2, h1]; simp

/-- Scalar lanes of the oracle's composition vanish at every Boolean row, given the asset cell at the
three asset rows (44, 508, and 460 for a transfer) and the withdrawal amount cell at the withdrawal row. -/
theorem scalar_lanes_zero26 (platform : I1.PlatformWord64)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hA : (r0 = 44 ∨ r0 = 508 ∨ (sp.variant = .PrivateTransfer ∧ r0 = 460)) →
      (z 1).eval x = baseToQ (absM31 sp.asset_id))
    (hW : sp.variant = .Withdrawal → core.option.Option.is_some sp.withdrawal_amount = true →
      (semanticWithdrawalRowPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 1 →
      (z 10).eval x = baseToQ (absM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))) (k : Nat) :
    (semanticScalarPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z k).eval x = 0 := by
  have a2 : (semanticAssetRowPolynomial (pointHighPolynomial point) (pointLowPolynomial point) 2#usize).eval x =
      if r0 = 44 then 1 else 0 := by
    unfold semanticAssetRowPolynomial
    rw [rowSelector_boolean point x r0 hr0 hp, assetRow_val26 platform 2#usize (by simp)]
    simp
  have a31 : (semanticAssetRowPolynomial (pointHighPolynomial point) (pointLowPolynomial point) 31#usize).eval x =
      if r0 = 508 then 1 else 0 := by
    unfold semanticAssetRowPolynomial
    rw [rowSelector_boolean point x r0 hr0 hp, assetRow_val26 platform 31#usize (by simp)]
    simp
  have a28 : (semanticAssetRowPolynomial (pointHighPolynomial point) (pointLowPolynomial point) 28#usize).eval x =
      if r0 = 460 then 1 else 0 := by
    unfold semanticAssetRowPolynomial
    rw [rowSelector_boolean point x r0 hr0 hp, assetRow_val26 platform 28#usize (by simp)]
    simp
  have hwr : (semanticWithdrawalRowPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 0 ∨
      (semanticWithdrawalRowPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 1 := by
    unfold semanticWithdrawalRowPolynomial
    rw [rowSelector_boolean point x r0 hr0 hp]
    split_ifs <;> simp
  unfold semanticScalarPolynomial scalarLanePolynomial
  by_cases hk : k = 0
  · simp only [hk, if_true, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, a2]
    by_cases h44 : r0 = 44
    · rw [if_pos h44, hA (Or.inl h44)]; simp
    · simp [h44]
  · simp only [hk, if_false]
    cases hv : sp.variant
    · -- private transfer
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, a31, a28]
      by_cases h508 : r0 = 508
      · by_cases h460 : r0 = 460
        · omega
        · rw [if_pos h508, if_neg h460, hA (Or.inr (Or.inl h508))]; simp
      · by_cases h460 : r0 = 460
        · rw [if_neg h508, if_pos h460, hA (Or.inr (Or.inr ⟨hv, h460⟩))]; simp
        · simp [h508, h460]
    · -- withdrawal
      by_cases hpres : core.option.Option.is_some sp.withdrawal_amount = true
      · simp only [hpres, if_true, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, a31]
        rcases hwr with h0 | h1
        · by_cases h508 : r0 = 508
          · rw [if_pos h508, hA (Or.inr (Or.inl h508))]; simp [h0]
          · simp [h508, h0]
        · rw [hW hv hpres h1]
          by_cases h508 : r0 = 508
          · rw [if_pos h508, hA (Or.inr (Or.inl h508))]; simp
          · simp [h508]
      · simp only [hpres, Bool.false_eq_true, if_false, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, a31]
        by_cases h508 : r0 = 508
        · rw [if_pos h508, hA (Or.inr (Or.inl h508))]; simp
        · simp [h508]


/-- Scalar lanes from the compile's asset cells: `AssetBank26` (a successful compile return), the column
agreement at the used Poseidon cells (rows 44, 460, 508 are local row 12), and the retained joins `hasset`
(the verifier's public asset is the compile's `p.asset`) and `hvar` (a transfer public is a transfer compile).
The withdrawal-amount cell (value auxiliary block row, lane 10) is the retained hypothesis `hW`. -/
theorem scalar_summand_zero26 (platform : I1.PlatformWord64)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (c : I1.Compilation) (tr : Bool) (a : U32) (hb : I2.AssetBank26 c tr a)
    (hasset : sp.asset_id = a) (hvar : sp.variant = .PrivateTransfer → tr = true)
    (columns : QColumns) (hag : ColumnsAgreePoseidon25 columns c)
    (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hW : sp.variant = .Withdrawal → core.option.Option.is_some sp.withdrawal_amount = true →
      (semanticWithdrawalRowPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 1 →
      (z 10).eval x = baseToQ (absM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))) (k : Nat) :
    (semanticScalarPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z k).eval x = 0 := by
  have ez : (z 1).eval x = colCell23 columns 1 r0 := by
    rw [hz 1 (by omega), claimAt_eval23 columns point x r0 hr0 hp 0 1 (by omega) (by omega), statementRow23_zero]
  refine scalar_lanes_zero26 platform sp point z x r0 hr0 hp ?_ hW k
  intro h
  have hcell : (r0 = 44 ∧ I2.bankWord9 c 1 r0 = a) ∨ (r0 = 508 ∧ I2.bankWord9 c 1 r0 = a) ∨
      (r0 = 460 ∧ I2.bankWord9 c 1 r0 = a) := by
    rcases h with h | h | h
    · exact Or.inl ⟨h, by rw [h]; exact hb.1⟩
    · exact Or.inr (Or.inl ⟨h, by rw [h]; exact hb.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.2, by rw [h.2]; exact hb.2.2 (hvar h.1)⟩)
  have hu : I2.UsedPoseidonCell25 1 r0 := by
    refine ⟨by omega, by omega, by omega⟩ 
  rw [ez, hag 1 r0 hu, baseToQ_word, hasset]
  rcases hcell with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e, baseToQ_word]

#print axioms scalar_summand_zero26
end I3
