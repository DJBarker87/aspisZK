import TerminalMap42i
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

theorem pointHighPolynomial_map42 (point : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (pointHighPolynomial point j42) = pointHighPolynomial (fun i => H (point i)) j42 := by
  classical
  simp only [pointHighPolynomial, selectorTree_map42 H hC]

#print axioms pointHighPolynomial_map42

theorem pointLowPolynomial_map42 (point : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (pointLowPolynomial point j42) = pointLowPolynomial (fun i => H (point i)) j42 := by
  classical
  simp only [pointLowPolynomial, selectorTree_map42 H hC]

#print axioms pointLowPolynomial_map42

theorem digestPublicBindingPolynomial_map42 (high low z old : Nat → Polynomial QM31Exact)
    (block lane : Usize) (expected : Array aspis_core.field.M31 8#usize) (j42 : Nat) :
    H (digestPublicBindingPolynomial high low z old block lane expected j42) = digestPublicBindingPolynomial (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) (fun i => H (old i)) block lane expected j42 := by
  classical
  simp only [digestPublicBindingPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(rowSelectorPolynomial_map42 H hC), (digestPrefixPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms digestPublicBindingPolynomial_map42

theorem digestAnchorPolynomial_map42 (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (digestAnchorPolynomial sp high low z j42) = digestAnchorPolynomial sp (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) j42 := by
  classical
  simp only [digestAnchorPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(digestPublicBindingPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms digestAnchorPolynomial_map42

theorem digestNullifierPolynomial_map42 (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (digestNullifierPolynomial sp high low z j42) = digestNullifierPolynomial sp (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) j42 := by
  classical
  simp only [digestNullifierPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(digestPublicBindingPolynomial_map42 H hC), (digestAnchorPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms digestNullifierPolynomial_map42

theorem digestRecipientPolynomial_map42 (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (digestRecipientPolynomial sp high low z j42) = digestRecipientPolynomial sp (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) j42 := by
  classical
  cases hh : sp.recipient <;> simp only [digestRecipientPolynomial, hh,
    digestNullifierPolynomial_map42 H hC, digestPublicBindingPolynomial_map42 H hC]

#print axioms digestRecipientPolynomial_map42

theorem digestPublicPrefixPolynomial_map42 (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (digestPublicPrefixPolynomial sp high low z j42) = digestPublicPrefixPolynomial sp (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) j42 := by
  classical
  simp only [digestPublicPrefixPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(digestPublicBindingPolynomial_map42 H hC), (digestRecipientPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms digestPublicPrefixPolynomial_map42

theorem digestPublicRootPolynomial_map42 (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (digestPublicRootPolynomial sp high low z j42) = digestPublicRootPolynomial sp (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) j42 := by
  classical
  simp only [digestPublicRootPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(digestPublicBindingPolynomial_map42 H hC), (digestPublicPrefixPolynomial_map42 H hC), (digestWalkPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms digestPublicRootPolynomial_map42

theorem publicDigestPolynomial_map42 (sp : DigestPublic) (high low z : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (publicDigestPolynomial sp high low z j42) = publicDigestPolynomial sp (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) j42 := by
  classical
  simp only [publicDigestPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(digestPublicBindingPolynomial_map42 H hC), (digestPublicRootPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms publicDigestPolynomial_map42

end I3
