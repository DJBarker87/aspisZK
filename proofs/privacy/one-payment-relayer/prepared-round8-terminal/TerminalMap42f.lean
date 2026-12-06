import TerminalMap42c
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable (H : Polynomial QM31Exact →+* Polynomial QM31Exact)
variable (hC : ∀ a, H (C a) = C a)
include hC

theorem maskSumPolynomial_map42 (p : Nat → Polynomial QM31Exact) (mask : U16) :
    H (maskSumPolynomial p mask) = maskSumPolynomial (fun i => H (p i)) mask := by
  classical
  simp only [maskSumPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(maskPathPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms maskSumPolynomial_map42

theorem activeCellPolynomial_map42 (high low : Nat → Polynomial QM31Exact) (b : Nat) :
    H (activeCellPolynomial high low b) = activeCellPolynomial (fun i => H (high i)) (fun i => H (low i)) b := by
  classical
  simp only [activeCellPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(maskSumPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms activeCellPolynomial_map42

theorem activePrefixPolynomial_map42 (high low : Nat → Polynomial QM31Exact) (k : Nat) :
    H (activePrefixPolynomial high low k) = activePrefixPolynomial (fun i => H (high i)) (fun i => H (low i)) k := by
  classical
  simp only [activePrefixPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(activeCellPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms activePrefixPolynomial_map42

theorem patternCellPolynomial_map42 (opening : Nat → Polynomial QM31Exact)
    (powers : Array aspis_core.field.QM31 16#usize)
    (pattern : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern) (i : Nat) :
    H (patternCellPolynomial opening powers pattern i) = patternCellPolynomial (fun i => H (opening i)) powers pattern i := by
  classical
  simp only [patternCellPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms patternCellPolynomial_map42

theorem patternPrefixPolynomial_map42 (opening : Nat → Polynomial QM31Exact)
    (powers : Array aspis_core.field.QM31 16#usize)
    (pattern : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern) (k : Nat) :
    H (patternPrefixPolynomial opening powers pattern k) = patternPrefixPolynomial (fun i => H (opening i)) powers pattern k := by
  classical
  simp only [patternPrefixPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(patternCellPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms patternPrefixPolynomial_map42

theorem compressedPatternPolynomial_map42 (lambda : aspis_core.field.QM31)
    (opening : Nat → Polynomial QM31Exact) (j : Nat) :
    H (compressedPatternPolynomial lambda opening j) = compressedPatternPolynomial lambda (fun i => H (opening i)) j := by
  classical
  simp only [compressedPatternPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(patternPrefixPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms compressedPatternPolynomial_map42

theorem occupancyInitialPolynomial_map42 (input output : Polynomial QM31Exact) (p : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (occupancyInitialPolynomial input output p j42) = occupancyInitialPolynomial (H input) (H output) (fun i => H (p i)) j42 := by
  classical
  simp only [occupancyInitialPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(updatePolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms occupancyInitialPolynomial_map42

theorem occupancyPolynomial_map42 (input output : Polynomial QM31Exact) (expected : QM31Exact) (p : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (occupancyPolynomial input output expected p j42) = occupancyPolynomial (H input) (H output) expected (fun i => H (p i)) j42 := by
  classical
  simp only [occupancyPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(updatePolynomial_map42 H hC), (occupancyInitialPolynomial_map42 H hC), (occupancyPrefixPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms occupancyPolynomial_map42

theorem occupancyInputPolynomial_map42 (high low : Nat → Polynomial QM31Exact) :
    H (occupancyInputPolynomial high low) = occupancyInputPolynomial (fun i => H (high i)) (fun i => H (low i)) := by
  classical
  simp only [occupancyInputPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(rowSelectorPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms occupancyInputPolynomial_map42

theorem occupancyOutputPolynomial_map42 (high low : Nat → Polynomial QM31Exact) :
    H (occupancyOutputPolynomial high low) = occupancyOutputPolynomial (fun i => H (high i)) (fun i => H (low i)) := by
  classical
  simp only [occupancyOutputPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(rowSelectorPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms occupancyOutputPolynomial_map42

theorem occupancyPackedPolynomial_map42 (variant : SemanticVariant) (high low p old : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (occupancyPackedPolynomial variant high low p old j42) = occupancyPackedPolynomial variant (fun i => H (high i)) (fun i => H (low i)) (fun i => H (p i)) (fun i => H (old i)) j42 := by
  classical
  simp only [occupancyPackedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(preweightedPolynomial_map42 H hC), (occupancyPolynomial_map42 H hC), (occupancyInputPolynomial_map42 H hC), (occupancyOutputPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms occupancyPackedPolynomial_map42

theorem valueSelectorPolynomial_map42 (high low : Nat → Polynomial QM31Exact) (k : Nat) :
    H (valueSelectorPolynomial high low k) = valueSelectorPolynomial (fun i => H (high i)) (fun i => H (low i)) k := by
  classical
  simp only [valueSelectorPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(rowSelectorPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms valueSelectorPolynomial_map42

theorem valueRangeSelectorPolynomial_map42 (high low : Nat → Polynomial QM31Exact) :
    H (valueRangeSelectorPolynomial high low) = valueRangeSelectorPolynomial (fun i => H (high i)) (fun i => H (low i)) := by
  classical
  simp only [valueRangeSelectorPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(valueSelectorPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms valueRangeSelectorPolynomial_map42

theorem valueBooleanPolynomial_map42 (z succ xor : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (valueBooleanPolynomial z succ xor j42) = valueBooleanPolynomial (fun i => H (z i)) (fun i => H (succ i)) (fun i => H (xor i)) j42 := by
  classical
  simp only [valueBooleanPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(booleanPrefixPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms valueBooleanPolynomial_map42

theorem reconstructionPolynomial_map42 (p : Nat → Polynomial QM31Exact) (n : Nat) :
    H (reconstructionPolynomial p n) = reconstructionPolynomial (fun i => H (p i)) n := by
  classical
  simp only [reconstructionPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms reconstructionPolynomial_map42

theorem valueReconstructionPolynomial_map42 (z succ xor : Nat → Polynomial QM31Exact) :
    H (valueReconstructionPolynomial z succ xor) = valueReconstructionPolynomial (fun i => H (z i)) (fun i => H (succ i)) (fun i => H (xor i)) := by
  classical
  simp only [valueReconstructionPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(reconstructionPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms valueReconstructionPolynomial_map42

theorem valueRawPolynomial_map42 (z succ xor : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (valueRawPolynomial z succ xor j42) = valueRawPolynomial (fun i => H (z i)) (fun i => H (succ i)) (fun i => H (xor i)) j42 := by
  classical
  simp only [valueRawPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(updatePolynomial_map42 H hC), (valueBooleanPolynomial_map42 H hC), (valueReconstructionPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms valueRawPolynomial_map42

theorem valueConservationSelector_map42 (high low : Nat → Polynomial QM31Exact) :
    H (valueConservationSelector high low) = valueConservationSelector (fun i => H (high i)) (fun i => H (low i)) := by
  classical
  simp only [valueConservationSelector]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(rowSelectorPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms valueConservationSelector_map42

theorem valueConservationPolynomial_map42 (fee : Polynomial QM31Exact) (high low z succ : Nat → Polynomial QM31Exact) (j : Nat) :
    H (valueConservationPolynomial fee high low z succ j) = valueConservationPolynomial (H fee) (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) (fun i => H (succ i)) j := by
  classical
  simp only [valueConservationPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(valueConservationSelector_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms valueConservationPolynomial_map42

theorem partialBitPolynomial_map42 (z succ xor : Nat → Polynomial QM31Exact) (j : Nat) :
    H (partialBitPolynomial z succ xor j) =
      partialBitPolynomial (fun i => H (z i)) (fun i => H (succ i)) (fun i => H (xor i)) j := by
  unfold partialBitPolynomial
  split_ifs <;> rfl

#print axioms partialBitPolynomial_map42

theorem partialRangePolynomial_map42 (z succ xor : Nat → Polynomial QM31Exact) (j : Nat) :
    H (partialRangePolynomial z succ xor j) =
      partialRangePolynomial (fun i => H (z i)) (fun i => H (succ i)) (fun i => H (xor i)) j := by
  classical
  unfold partialRangePolynomial
  split_ifs <;> simp only [map_sub,map_pow,map_sum,map_mul,map_zero,hC,
    partialBitPolynomial_map42 H hC]

#print axioms partialRangePolynomial_map42

theorem valuePackedPolynomial_map42 (fee : Polynomial QM31Exact) (high low z succ xor old : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (valuePackedPolynomial fee high low z succ xor old j42) = valuePackedPolynomial (H fee) (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) (fun i => H (succ i)) (fun i => H (xor i)) (fun i => H (old i)) j42 := by
  classical
  simp only [valuePackedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(preweightedPolynomial_map42 H hC), (valueRangeSelectorPolynomial_map42 H hC), (valueRawPolynomial_map42 H hC), (valueConservationPolynomial_map42 H hC fee), (valueConservationSelector_map42 H hC), (partialRangePolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms valuePackedPolynomial_map42

theorem pathSelectorPolynomial_map42 (high low : Nat → Polynomial QM31Exact) :
    H (pathSelectorPolynomial high low) = pathSelectorPolynomial (fun i => H (high i)) (fun i => H (low i)) := by
  classical
  simp only [pathSelectorPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(highRangePolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms pathSelectorPolynomial_map42

theorem pathPackedPolynomial_map42 (high low p ps old : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (pathPackedPolynomial high low p ps old j42) = pathPackedPolynomial (fun i => H (high i)) (fun i => H (low i)) (fun i => H (p i)) (fun i => H (ps i)) (fun i => H (old i)) j42 := by
  classical
  simp only [pathPackedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(preweightedPolynomial_map42 H hC), (pathSelectorPolynomial_map42 H hC), (pathPrefixPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms pathPackedPolynomial_map42

theorem scalarLanePolynomial_map42 (variant : SemanticVariant) (present : Bool)
    (input output transfer withdrawal : Polynomial QM31Exact) (k : Nat) :
    H (scalarLanePolynomial variant present input output transfer withdrawal k) = scalarLanePolynomial variant present (H input) (H output) (H transfer) (H withdrawal) k := by
  classical
  cases variant <;> simp only [scalarLanePolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms scalarLanePolynomial_map42

theorem semanticAssetRowPolynomial_map42 (high low : Nat → Polynomial QM31Exact) (block : Usize) :
    H (semanticAssetRowPolynomial high low block) = semanticAssetRowPolynomial (fun i => H (high i)) (fun i => H (low i)) block := by
  classical
  simp only [semanticAssetRowPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(rowSelectorPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms semanticAssetRowPolynomial_map42

theorem semanticWithdrawalRowPolynomial_map42 (high low : Nat → Polynomial QM31Exact) :
    H (semanticWithdrawalRowPolynomial high low) = semanticWithdrawalRowPolynomial (fun i => H (high i)) (fun i => H (low i)) := by
  classical
  simp only [semanticWithdrawalRowPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(rowSelectorPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms semanticWithdrawalRowPolynomial_map42

theorem semanticScalarPolynomial_map42 (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (high low z : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (semanticScalarPolynomial sp high low z j42) = semanticScalarPolynomial sp (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) j42 := by
  classical
  simp only [semanticScalarPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(scalarLanePolynomial_map42 H hC), (semanticAssetRowPolynomial_map42 H hC), (semanticWithdrawalRowPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms semanticScalarPolynomial_map42

end I3
