import TerminalMap42h
import TerminalMap42d
import TerminalMap42g2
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

theorem semanticFourPrefixPolynomial_map42 (fee : Polynomial QM31Exact) (variant : SemanticVariant) (high low z succ xor : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (semanticFourPrefixPolynomial fee variant high low z succ xor j42) = semanticFourPrefixPolynomial (H fee) variant (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) (fun i => H (succ i)) (fun i => H (xor i)) j42 := by
  classical
  simp only [semanticFourPrefixPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(occupancyPackedPolynomial_map42 H hC), (valuePackedPolynomial_map42 H hC fee), (pathPackedPolynomial_map42 H hC), (schedulePackedPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms semanticFourPrefixPolynomial_map42

theorem semanticPackedPolynomial_map42 (sp : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (high low z succ xor digest : Nat → Polynomial QM31Exact) (j42 : Nat) :
    H (semanticPackedPolynomial sp high low z succ xor digest j42) = semanticPackedPolynomial sp (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) (fun i => H (succ i)) (fun i => H (xor i)) (fun i => H (digest i)) j42 := by
  classical
  simp only [semanticPackedPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(preweightedPolynomial_map42 H hC), (semanticFourPrefixPolynomial_map42 H hC), (semanticScalarPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms semanticPackedPolynomial_map42


theorem copyOraclePolynomial_map42 (lambda : aspis_core.field.QM31) (chi : QM31Exact)
    (high low opening : Nat → Polynomial QM31Exact) (helper : Polynomial QM31Exact)
    (append : U64) (variant : CopyVariant) :
    H (copyOraclePolynomial lambda chi high low opening helper append variant) =
    copyOraclePolynomial lambda chi (fun i => H (high i)) (fun i => H (low i)) (fun i => H (opening i)) (H helper) append variant := by
  simp only [copyOraclePolynomial, map_mul, activePrefixPolynomial_map42 H hC,
    copyResidualPolynomial_map42 H hC, copyPolyRow_map42 H hC,
    copyFoldPolynomial_map42 H hC, compressedPatternPolynomial_map42 H hC]

#print axioms copyOraclePolynomial_map42
end I3
