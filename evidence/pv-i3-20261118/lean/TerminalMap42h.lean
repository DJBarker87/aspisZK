import TerminalMap42f
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
attribute [local irreducible] initialLanePolynomial absorptionLanePolynomial semanticSchedulePolynomial
variable (H : Polynomial QM31Exact →+* Polynomial QM31Exact)
variable (hC : ∀ a, H (C a) = C a)
include hC

theorem semanticSchedulePolynomial_fst_map42 (variant : SemanticVariant)
    (high low opening : Nat → Polynomial QM31Exact) (j : Nat) :
    H ((semanticSchedulePolynomial variant high low opening).1 j) =
      (semanticSchedulePolynomial variant (fun i => H (high i)) (fun i => H (low i)) (fun i => H (opening i))).1 j := by
  simp only [semanticSchedulePolynomial, initialLanePolynomial_map42 H hC, initialVariantPolynomial_map42 H hC,
    absorptionLanePolynomial_map42 H hC, updatePolynomial_map42 H hC, highRangePolynomial_map42 H hC,
    map_add, map_sub, map_mul, hC]

#print axioms semanticSchedulePolynomial_fst_map42

theorem semanticSchedulePolynomial_snd_map42 (variant : SemanticVariant)
    (high low opening : Nat → Polynomial QM31Exact) (j : Nat) :
    H ((semanticSchedulePolynomial variant high low opening).2 j) =
      (semanticSchedulePolynomial variant (fun i => H (high i)) (fun i => H (low i)) (fun i => H (opening i))).2 j := by
  simp only [semanticSchedulePolynomial, initialLanePolynomial_map42 H hC, initialVariantPolynomial_map42 H hC,
    absorptionLanePolynomial_map42 H hC, updatePolynomial_map42 H hC, highRangePolynomial_map42 H hC,
    map_add, map_sub, map_mul, hC]

#print axioms semanticSchedulePolynomial_snd_map42

theorem schedulePackedPolynomial_map42 (variant : SemanticVariant) (high low opening old : Nat → Polynomial QM31Exact) (j : Nat) :
    H (schedulePackedPolynomial variant high low opening old j) =
    schedulePackedPolynomial variant (fun i => H (high i)) (fun i => H (low i)) (fun i => H (opening i)) (fun i => H (old i)) j := by
  simp only [schedulePackedPolynomial, preweightedPolynomial_map42 H hC,
    semanticSchedulePolynomial_fst_map42 H hC, semanticSchedulePolynomial_snd_map42 H hC]

#print axioms schedulePackedPolynomial_map42
end I3
