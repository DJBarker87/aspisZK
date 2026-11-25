import TerminalMap42a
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

theorem weightedFoldPolynomial_map42 (theta : QM31Exact) (n : Nat) (initial : Polynomial QM31Exact)
    (coeff : Nat → Polynomial QM31Exact) :
    H (weightedFoldPolynomial theta n initial coeff) = weightedFoldPolynomial theta n (H initial) (fun i => H (coeff i)) := by
  classical
  simp only [weightedFoldPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms weightedFoldPolynomial_map42

theorem compositionPolynomial_map42 (theta : QM31Exact) (copy : Polynomial QM31Exact)
    (semantic poseidon : Nat → Polynomial QM31Exact) :
    H (compositionPolynomial theta copy semantic poseidon) = compositionPolynomial theta (H copy) (fun i => H (semantic i)) (fun i => H (poseidon i)) := by
  classical
  simp only [compositionPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(weightedFoldPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms compositionPolynomial_map42

theorem rowSelectorPolynomial_map42 (high low : Nat → Polynomial QM31Exact) (row : Usize) :
    H (rowSelectorPolynomial high low row) = rowSelectorPolynomial (fun i => H (high i)) (fun i => H (low i)) row := by
  classical
  simp only [rowSelectorPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms rowSelectorPolynomial_map42

theorem endpointValuePolynomial_map42 (old : Nat → Polynomial QM31Exact) (selector pattern : Polynomial QM31Exact)
    (tag : QM31Exact) (slot j : Nat) :
    H (endpointValuePolynomial old selector pattern tag slot j) = endpointValuePolynomial (fun i => H (old i)) (H selector) (H pattern) tag slot j := by
  classical
  simp only [endpointValuePolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms endpointValuePolynomial_map42

theorem endpointWeightPolynomial_map42 (old : Nat → Polynomial QM31Exact) (selector : Polynomial QM31Exact)
    (weight : QM31Exact) (slot j : Nat) :
    H (endpointWeightPolynomial old selector weight slot j) = endpointWeightPolynomial (fun i => H (old i)) (H selector) weight slot j := by
  classical
  simp only [endpointWeightPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms endpointWeightPolynomial_map42

theorem towerPackPolynomial_map42 (p : Nat → Polynomial QM31Exact) (start : Nat) :
    H (towerPackPolynomial p start) = towerPackPolynomial (fun i => H (p i)) start := by
  classical
  simp only [towerPackPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms towerPackPolynomial_map42

theorem unalignedValuePolynomial_map42 (p : Nat → Polynomial QM31Exact) (start count group slot : Nat) :
    H (unalignedValuePolynomial p start count group slot) = unalignedValuePolynomial (fun i => H (p i)) start count group slot := by
  classical
  simp only [unalignedValuePolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms unalignedValuePolynomial_map42

theorem unalignedPackedPolynomial_map42 (p : Nat → Polynomial QM31Exact) (start count group : Nat) :
    H (unalignedPackedPolynomial p start count group) = unalignedPackedPolynomial (fun i => H (p i)) start count group := by
  classical
  simp only [unalignedPackedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(towerPackPolynomial_map42 H hC), (unalignedValuePolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms unalignedPackedPolynomial_map42

theorem preweightedPrefixPolynomial_map42 (old values : Nat → Polynomial QM31Exact) (start count first next j : Nat) :
    H (preweightedPrefixPolynomial old values start count first next j) = preweightedPrefixPolynomial (fun i => H (old i)) (fun i => H (values i)) start count first next j := by
  classical
  simp only [preweightedPrefixPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(unalignedPackedPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms preweightedPrefixPolynomial_map42

theorem preweightedPolynomial_map42 (old values : Nat → Polynomial QM31Exact) (start count : Nat) (j42 : Nat) :
    H (preweightedPolynomial old values start count j42) = preweightedPolynomial (fun i => H (old i)) (fun i => H (values i)) start count j42 := by
  classical
  simp only [preweightedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(preweightedPrefixPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms preweightedPolynomial_map42

theorem updatePolynomial_map42 (p : Nat → Polynomial QM31Exact) (idx : Nat) (value : Polynomial QM31Exact) (j : Nat) :
    H (updatePolynomial p idx value j) = updatePolynomial (fun i => H (p i)) idx (H value) j := by
  classical
  simp only [updatePolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms updatePolynomial_map42

theorem highRangePolynomial_map42 (high : Nat → Polynomial QM31Exact) (lo count : Nat) :
    H (highRangePolynomial high lo count) = highRangePolynomial (fun i => H (high i)) lo count := by
  classical
  simp only [highRangePolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms highRangePolynomial_map42

theorem initialVariantPolynomial_map42 (variant : SemanticVariant) (a b c : Polynomial QM31Exact) (k : Nat) :
    H (initialVariantPolynomial variant a b c k) = initialVariantPolynomial variant (H a) (H b) (H c) k := by
  classical
  cases variant <;> simp only [initialVariantPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms initialVariantPolynomial_map42

theorem initialLanePolynomial_map42 (rate full : Polynomial QM31Exact) (opening : Nat → Polynomial QM31Exact) (lane : Nat) :
    H (initialLanePolynomial rate full opening lane) = initialLanePolynomial (H rate) (H full) (fun i => H (opening i)) lane := by
  classical
  simp only [initialLanePolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms initialLanePolynomial_map42

theorem absorptionBlocksPolynomial_map42 (fixed two eight nodes : Polynomial QM31Exact) (lane : Nat) :
    H (absorptionBlocksPolynomial fixed two eight nodes lane) = absorptionBlocksPolynomial (H fixed) (H two) (H eight) (H nodes) lane := by
  classical
  simp only [absorptionBlocksPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms absorptionBlocksPolynomial_map42

theorem absorptionLanePolynomial_map42 (low fixed two eight nodes : Polynomial QM31Exact)
    (opening : Nat → Polynomial QM31Exact) (lane : Nat) :
    H (absorptionLanePolynomial low fixed two eight nodes opening lane) = absorptionLanePolynomial (H low) (H fixed) (H two) (H eight) (H nodes) (fun i => H (opening i)) lane := by
  classical
  simp only [absorptionLanePolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(absorptionBlocksPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms absorptionLanePolynomial_map42

theorem preparedProductsPolynomial_map42 (a b : Nat → Polynomial QM31Exact) :
    H (preparedProductsPolynomial a b) = preparedProductsPolynomial (fun i => H (a i)) (fun i => H (b i)) := by
  classical
  simp only [preparedProductsPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms preparedProductsPolynomial_map42

theorem baseConstantsPolynomial_map42 (constants : Array U32 16#usize) (i : Nat) :
    H (baseConstantsPolynomial constants i) = baseConstantsPolynomial constants i := by
  classical
  simp only [baseConstantsPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms baseConstantsPolynomial_map42

theorem threeConstantPolynomial_map42 (a b c : Polynomial QM31Exact) (u v w : M31Exact) :
    H (threeConstantPolynomial a b c u v w) = threeConstantPolynomial (H a) (H b) (H c) u v w := by
  classical
  simp only [threeConstantPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms threeConstantPolynomial_map42

theorem internalConstantPolynomial_map42 (low : Nat → Polynomial QM31Exact) (parity : Nat) :
    H (internalConstantPolynomial low parity) = internalConstantPolynomial (fun i => H (low i)) parity := by
  classical
  simp only [internalConstantPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms internalConstantPolynomial_map42

theorem guardedPolynomial_map42 (p : Nat → Polynomial QM31Exact) (n j : Nat) :
    H (guardedPolynomial p n j) = guardedPolynomial (fun i => H (p i)) n j := by
  classical
  simp only [guardedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms guardedPolynomial_map42

theorem selectedOpeningPolynomial_map42 (claims : Nat → Polynomial QM31Exact) (w : Nat) (j42 : Nat) :
    H (selectedOpeningPolynomial claims w j42) = selectedOpeningPolynomial (fun i => H (claims i)) w j42 := by
  classical
  simp only [selectedOpeningPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(guardedPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms selectedOpeningPolynomial_map42

end I3
