import TerminalMap42e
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

theorem packedLocalPolynomial_map42 (p : Nat → Polynomial QM31Exact) :
    H (packedLocalPolynomial p) = packedLocalPolynomial (fun i => H (p i)) := by
  classical
  simp only [packedLocalPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(towerPackPolynomial_map42 H hC), (externalMatrixRow_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms packedLocalPolynomial_map42

theorem packedGroupPolynomial_map42 (p : Nat → Polynomial QM31Exact) (group : Nat) :
    H (packedGroupPolynomial p group) = packedGroupPolynomial (fun i => H (p i)) group := by
  classical
  simp only [packedGroupPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(packedLocalPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms packedGroupPolynomial_map42

theorem packedExternalPolynomial_map42 (p : Nat → Polynomial QM31Exact) (group : Nat) :
    H (packedExternalPolynomial p group) = packedExternalPolynomial (fun i => H (p i)) group := by
  classical
  simp only [packedExternalPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(packedGroupPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms packedExternalPolynomial_map42

theorem fullRoundPackedPolynomial_map42 (state constants : Nat → Polynomial QM31Exact) (group : Nat) :
    H (fullRoundPackedPolynomial state constants group) = fullRoundPackedPolynomial (fun i => H (state i)) (fun i => H (constants i)) group := by
  classical
  simp only [fullRoundPackedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(packedExternalPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms fullRoundPackedPolynomial_map42

theorem fullRoundPolynomial_map42 (state constants : Nat → Polynomial QM31Exact) (j : Nat) :
    H (fullRoundPolynomial state constants j) = fullRoundPolynomial (fun i => H (state i)) (fun i => H (constants i)) j := by
  classical
  simp only [fullRoundPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(poseidonExternal_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms fullRoundPolynomial_map42

theorem leadingAbsorptionPolynomial_map42 (p xor : Nat → Polynomial QM31Exact) (i : Nat) :
    H (leadingAbsorptionPolynomial p xor i) = leadingAbsorptionPolynomial (fun i => H (p i)) (fun i => H (xor i)) i := by
  classical
  simp only [leadingAbsorptionPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms leadingAbsorptionPolynomial_map42

theorem leadingExternalPolynomial_map42 (p px : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (leadingExternalPolynomial p px j42) = leadingExternalPolynomial (fun i => H (p i)) (fun i => H (px i)) j42 := by
  classical
  simp only [leadingExternalPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(leadingAbsorptionPolynomial_map42 H hC), (poseidonExternal_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms leadingExternalPolynomial_map42

theorem leadingPairPackedPolynomial_map42 (p px : Nat → Polynomial QM31Exact) (group : Nat) :
    H (leadingPairPackedPolynomial p px group) = leadingPairPackedPolynomial (fun i => H (p i)) (fun i => H (px i)) group := by
  classical
  simp only [leadingPairPackedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(fullRoundPackedPolynomial_map42 H hC), (fullRoundPolynomial_map42 H hC), (leadingExternalPolynomial_map42 H hC), (baseConstantsPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms leadingPairPackedPolynomial_map42

theorem interpolatedColumnPolynomial_map42 (a b c : Array U32 16#usize) (low : Nat → Polynomial QM31Exact) (i : Nat) :
    H (interpolatedColumnPolynomial a b c low i) = interpolatedColumnPolynomial a b c (fun i => H (low i)) i := by
  classical
  simp only [interpolatedColumnPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(threeConstantPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms interpolatedColumnPolynomial_map42

theorem evenFullConstantPolynomial_map42 (low : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (evenFullConstantPolynomial low j42) = evenFullConstantPolynomial (fun i => H (low i)) j42 := by
  classical
  simp only [evenFullConstantPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(interpolatedColumnPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms evenFullConstantPolynomial_map42

theorem oddFullConstantPolynomial_map42 (low : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (oddFullConstantPolynomial low j42) = oddFullConstantPolynomial (fun i => H (low i)) j42 := by
  classical
  simp only [oddFullConstantPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(interpolatedColumnPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms oddFullConstantPolynomial_map42

theorem interpolatedFullPackedPolynomial_map42 (p low : Nat → Polynomial QM31Exact) (group : Nat) :
    H (interpolatedFullPackedPolynomial p low group) = interpolatedFullPackedPolynomial (fun i => H (p i)) (fun i => H (low i)) group := by
  classical
  simp only [interpolatedFullPackedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(fullRoundPackedPolynomial_map42 H hC), (fullRoundPolynomial_map42 H hC), (evenFullConstantPolynomial_map42 H hC), (oddFullConstantPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms interpolatedFullPackedPolynomial_map42

theorem internalPowerPolynomial_map42 (p : Nat → Polynomial QM31Exact) (c : Polynomial QM31Exact) (i : Nat) :
    H (internalPowerPolynomial p c i) = internalPowerPolynomial (fun i => H (p i)) (H c) i := by
  classical
  simp only [internalPowerPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms internalPowerPolynomial_map42

theorem internalRoundPolynomial_map42 (p : Nat → Polynomial QM31Exact) (c : Polynomial QM31Exact) (i : Nat) :
    H (internalRoundPolynomial p c i) = internalRoundPolynomial (fun i => H (p i)) (H c) i := by
  classical
  simp only [internalRoundPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(internalPowerPolynomial_map42 H hC), (internalLinear_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms internalRoundPolynomial_map42

theorem poseidonLowWeights_map42 (low : Nat → Polynomial QM31Exact) (k : Nat) :
    H (poseidonLowWeights low k) = poseidonLowWeights (fun i => H (low i)) k := by
  classical
  simp only [poseidonLowWeights]
  all_goals (try split_ifs) <;> (try split) <;> simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms poseidonLowWeights_map42

theorem poseidonPredictedPolynomial_map42 (p px low : Nat → Polynomial QM31Exact) (group k : Nat) :
    H (poseidonPredictedPolynomial p px low group k) = poseidonPredictedPolynomial (fun i => H (p i)) (fun i => H (px i)) (fun i => H (low i)) group k := by
  classical
  simp only [poseidonPredictedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(leadingPairPackedPolynomial_map42 H hC), (interpolatedFullPackedPolynomial_map42 H hC), (towerPackPolynomial_map42 H hC), (internalRoundPolynomial_map42 H hC), (internalConstantPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms poseidonPredictedPolynomial_map42

end I3
