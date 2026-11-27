import CompilerRowOccLanes27
import CompilerRowSchedulePacked26
import CompilerRowOccFree27
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

open aspis_statement.pool_v1 in
theorem input_occ_row27 :
    pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW = ok 1017#usize := by
  unfold pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW
  rw [I2.usize_mul_small10 63#usize 16#usize (by decide)]
  simp only [bind_tc_eq, bind_ok]
  rw [I2.usize_add_small10 _ _ (by simp [I2.usizen9])]
  first | rfl | (congr 1)

open aspis_statement.pool_v1 in
theorem output_occ_row27 :
    pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW = ok 1018#usize := by
  unfold pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW
  rw [I2.usize_mul_small10 63#usize 16#usize (by decide)]
  simp only [bind_tc_eq, bind_ok]
  rw [I2.usize_add_small10 _ _ (by simp [I2.usizen9])]
  first | rfl | (congr 1)

theorem occupancyExpected_PT27 : occupancyExpected .PrivateTransfer = 1 := by
  unfold occupancyExpected
  have : aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output .PrivateTransfer = ok 1#u32 := rfl
  rw [successfulValue_eq _ _ this, baseToQ_word]
  simp

theorem occupancyExpected_W27 : occupancyExpected .Withdrawal = 0 := by
  unfold occupancyExpected
  have : aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output .Withdrawal = ok 0#u32 := rfl
  rw [successfulValue_eq _ _ this, baseToQ_word]
  simp

theorem occupancy_lanes_zero27 (variant : SemanticVariant) (tr : Bool)
    (hv : variant = if tr then .PrivateTransfer else .Withdrawal)
    (point p : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (Nin Nout : Nat → Nat)
    (hin : r0 = 1017 → (∀ j, j < 11 → (p j).eval x = (Nin j : QM31Exact)) ∧ OccRow27 Nin ∧
      (Nin 10 = 0 ∨ Nin 0 = 1))
    (hout : r0 = 1018 → (∀ j, j < 10 → (p j).eval x = (Nout j : QM31Exact)) ∧ OccRow27 Nout ∧
      Nout 0 = (if tr then 1 else 0)) (k : Nat) :
    (occupancyPolynomial (occupancyInputPolynomial (pointHighPolynomial point) (pointLowPolynomial point))
      (occupancyOutputPolynomial (pointHighPolynomial point) (pointLowPolynomial point))
      (occupancyExpected variant) p k).eval x = 0 := by
  have iv : (occupancyInputPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x =
      if r0 = 1017 then 1 else 0 := by
    unfold occupancyInputPolynomial
    rw [rowSelector_boolean point x r0 hr0 hp, successfulValue_eq _ _ input_occ_row27]
    by_cases h : r0 = 1017
    · subst h; simp
    · rw [if_neg h, if_neg]; intro hh; exact h hh.symm
  have ov : (occupancyOutputPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x =
      if r0 = 1018 then 1 else 0 := by
    unfold occupancyOutputPolynomial
    rw [rowSelector_boolean point x r0 hr0 hp, successfulValue_eq _ _ output_occ_row27]
    by_cases h : r0 = 1018
    · subst h; simp
    · rw [if_neg h, if_neg]; intro hh; exact h hh.symm
  have hex : occupancyExpected variant = if tr then 1 else 0 := by
    cases tr
    · rw [hv]; exact occupancyExpected_W27
    · rw [hv]; exact occupancyExpected_PT27
  by_cases h17 : r0 = 1017
  · have h18 : ¬ r0 = 1018 := by omega
    obtain ⟨ha, hr, hsel⟩ := hin h17
    have e1 : (occupancyInputPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 1 := by
      rw [iv, if_pos h17]
    have e2 : (occupancyOutputPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 0 := by
      rw [ov, if_neg h18]
    refine occupancy_eval27 1 0 _ (fun j => (p j).eval x)
      (Or.inr (rowAlg_of_occRow27 Nin hr _ (fun j hj => ha j (by omega)))) ?_ _ _ p x e1 e2 (fun _ _ => rfl) k
    show 1 * ((p 10).eval x * (1 - (p 0).eval x)) + 0 * ((p 0).eval x - _) = 0
    rw [ha 10 (by omega), ha 0 (by omega)]
    rcases hsel with h | h
    · rw [h]; simp
    · rw [h]; simp
  · by_cases h18 : r0 = 1018
    · obtain ⟨ha, hr, hex0⟩ := hout h18
      have e1 : (occupancyInputPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 0 := by
        rw [iv, if_neg h17]
      have e2 : (occupancyOutputPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 1 := by
        rw [ov, if_pos h18]
      refine occupancy_eval27 0 1 _ (fun j => (p j).eval x)
        (Or.inr (rowAlg_of_occRow27 Nout hr _ (fun j hj => ha j hj))) ?_ _ _ p x e1 e2 (fun _ _ => rfl) k
      show 0 * ((p 10).eval x * (1 - (p 0).eval x)) + 1 * ((p 0).eval x - occupancyExpected variant) = 0
      rw [hex, ha 0 (by omega), hex0]
      cases tr <;> simp
    · have e1 : (occupancyInputPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 0 := by
        rw [iv, if_neg h17]
      have e2 : (occupancyOutputPolynomial (pointHighPolynomial point) (pointLowPolynomial point)).eval x = 0 := by
        rw [ov, if_neg h18]
      refine occupancy_eval27 0 0 _ (fun j => (p j).eval x) (Or.inl (by simp)) (by simp) _ _ p x e1 e2
        (fun _ _ => rfl) k

theorem occupancy_summand_zero27 (variant : SemanticVariant) (tr : Bool)
    (hv : variant = if tr then .PrivateTransfer else .Withdrawal)
    (point p : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (Nin Nout : Nat → Nat)
    (hin : r0 = 1017 → (∀ j, j < 11 → (p j).eval x = (Nin j : QM31Exact)) ∧ OccRow27 Nin ∧
      (Nin 10 = 0 ∨ Nin 0 = 1))
    (hout : r0 = 1018 → (∀ j, j < 10 → (p j).eval x = (Nout j : QM31Exact)) ∧ OccRow27 Nout ∧
      Nout 0 = (if tr then 1 else 0)) (j : Nat) :
    (occupancyPackedPolynomial variant (pointHighPolynomial point) (pointLowPolynomial point) p (fun _ => 0) j).eval x = 0 := by
  unfold occupancyPackedPolynomial
  exact preweighted_zero26 _ _ x 0 12 (fun _ => by simp)
    (fun k _ => occupancy_lanes_zero27 variant tr hv point p x r0 hr0 hp Nin Nout hin hout k) j

#print axioms occupancy_summand_zero27
end I3
