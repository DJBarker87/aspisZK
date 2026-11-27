import TerminalMap42k
import TerminalMap42j
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
attribute [local irreducible] assembledCompositionPolynomial completeCompositionPolynomial completeTerminalPolynomial
variable (H : Polynomial QM31Exact →+* Polynomial QM31Exact)
variable (hC : ∀ a, H (C a) = C a)
include hC

theorem assembledCompositionPolynomial_map42 (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (lambda : aspis_core.field.QM31) (chi theta : QM31Exact) (append : U64) (variant : CopyVariant)
    (high low z succ xor digest : Nat → Polynomial QM31Exact) (helper : Polynomial QM31Exact) :
    H (assembledCompositionPolynomial sp lambda chi theta append variant high low z succ xor digest helper) = assembledCompositionPolynomial sp lambda chi theta append variant (fun i => H (high i)) (fun i => H (low i)) (fun i => H (z i)) (fun i => H (succ i)) (fun i => H (xor i)) (fun i => H (digest i)) (H helper) := by
  classical
  simp only [assembledCompositionPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(compositionPolynomial_map42 H hC), (copyOraclePolynomial_map42 H hC), (semanticPackedPolynomial_map42 H hC), (projectedPoseidonPolynomial_map42 H hC), (highRangePolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms assembledCompositionPolynomial_map42

theorem completeCompositionPolynomial_map42 (sp : DigestPublic) (lambda : aspis_core.field.QM31) (chi theta : QM31Exact)
    (claims point : Nat → Polynomial QM31Exact) :
    H (completeCompositionPolynomial sp lambda chi theta claims point) = completeCompositionPolynomial sp lambda chi theta (fun i => H (claims i)) (fun i => H (point i)) := by
  classical
  simp only [completeCompositionPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(assembledCompositionPolynomial_map42 H hC), (pointHighPolynomial_map42 H hC), (pointLowPolynomial_map42 H hC), (selectedOpeningPolynomial_map42 H hC), (publicDigestPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms completeCompositionPolynomial_map42

theorem completeTerminalPolynomial_map42 (sp : DigestPublic) (lambda : aspis_core.field.QM31) (chi theta mu : QM31Exact)
    (zc : Fin 10 → QM31Exact) (p coord : Nat → Polynomial QM31Exact) :
    H (completeTerminalPolynomial sp lambda chi theta mu zc p coord) = completeTerminalPolynomial sp lambda chi theta mu zc (fun i => H (p i)) (fun i => H (coord i)) := by
  classical
  simp only [completeTerminalPolynomial]
  all_goals (try split_ifs) <;> (try split) <;> simp only [(terminalPartsPolynomial_map42 H hC), (equalityPolynomial_map42 H hC), (completeCompositionPolynomial_map42 H hC), (activePrefixPolynomial_map42 H hC), (pointHighPolynomial_map42 H hC), (pointLowPolynomial_map42 H hC), map_add, map_mul, map_sub, map_neg, map_pow, map_sum, map_prod, map_zero, map_one, map_natCast, map_ofNat, hC, Pi.add_apply, Pi.zero_apply]

#print axioms completeTerminalPolynomial_map42

end I3
