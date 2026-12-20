import F2NightEncoderEval
import F2NightCloseCost

/-! Count coefficient visits in the full-coordinate distance filter. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisPool.AlgorithmicCircleDecoderV7 AspisWideTower
open AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisWide.GSInitialMessageCandidateFilter
open scoped BigOperators

/-- Every coordinate contributes its encoder cost, including mismatches. -/
def countAgreement {K : Type} [DecidableEq K] {n : Nat}
    (received : Fin n → K) (encoded : Fin n → K × Nat) : Nat × Nat :=
  ((Finset.univ.filter fun i => received i = (encoded i).1).card,
    ∑ i : Fin n, (encoded i).2)

theorem countAgreement_le {K : Type} [DecidableEq K] {n : Nat}
    (received : Fin n → K) (encoded : Fin n → K × Nat) (cap : Nat)
    (h : ∀ i, (encoded i).2 ≤ cap) :
    (countAgreement received encoded).2 ≤ n * cap := by
  calc
    _ ≤ ∑ _ : Fin n, cap := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

example : countAgreement (fun _ : Fin 2 => 0) (fun _ => (1, 3)) = (0, 6) := by decide

def countRuntimeAgreement (received : InitialWord WideExact) (m : InitialMessage WideExact) :
    Nat × Nat :=
  countAgreement received (initialEncoderEvalSteps m)

theorem countRuntimeAgreement_result (received : InitialWord WideExact)
    (m : InitialMessage WideExact) :
    (countRuntimeAgreement received m).1 = agreementCount received (initialRuntimeEncoder m) := by
  simp only [countRuntimeAgreement, countAgreement, agreementCount, initialEncoderEvalSteps_exact]

theorem countRuntimeAgreement_visits_le (received : InitialWord WideExact)
    (m : InitialMessage WideExact) :
    (countRuntimeAgreement received m).2 ≤ 1048576 * 1025 :=
  countAgreement_le received (initialEncoderEvalSteps m) 1025 (initialEncoderEvalSteps_le m)

attribute [local irreducible] filterCandidates countRuntimeAgreement

/-- Keep the old lane output and counters, and add a separate encoder cost. -/
def countEncoderClose (received : InitialWord WideExact) (raw : List (List WideExact)) :
    CloseLane × Nat :=
  let ms := filterCandidates raw
  let scored := ms.map (fun m => (m, countRuntimeAgreement received m))
  (((scored.filter fun x => decide (38230 ≤ x.2.1)).map Prod.fst,
    raw.length, ms.length * Fintype.card (Fin 1048576)),
    (scored.map fun x => x.2.2).sum)

private theorem scored_filter {M : Type} (score : M → Nat × Nat) (ms : List M) (cut : Nat) :
    (((ms.map fun m => (m, score m)).filter fun x => decide (cut ≤ x.2.1)).map Prod.fst) =
      ms.filter (fun m => decide (cut ≤ (score m).1)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : cut ≤ (score m).1 <;> simp only [h, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]

theorem countEncoderClose_lane (received : InitialWord WideExact) (raw : List (List WideExact)) :
    (countEncoderClose received raw).1 = countClose received raw := by
  simp only [countEncoderClose, countClose, scored_filter, countRuntimeAgreement_result]

private theorem score_sum_le {M : Type} (ms : List M) (cost : M → Nat) (cap : Nat)
    (h : ∀ m, cost m ≤ cap) : (ms.map cost).sum ≤ ms.length * cap := by
  induction ms with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h m) ih).trans (Nat.add_comm _ _).le

theorem countEncoderClose_visits_le (received : InitialWord WideExact) (raw : List (List WideExact)) :
    (countEncoderClose received raw).2 ≤ (countClose received raw).2.2 * 1025 := by
  simp only [countEncoderClose, countClose, List.map_map, Function.comp_def, Fintype.card_fin,
    Nat.mul_assoc]
  exact score_sum_le _ (fun m => (countRuntimeAgreement received m).2) _
    (countRuntimeAgreement_visits_le received)

#print axioms countAgreement_le
#print axioms countRuntimeAgreement_result
#print axioms countRuntimeAgreement_visits_le
#print axioms countEncoderClose_lane
#print axioms countEncoderClose_visits_le

end AspisE2E.F2Night
