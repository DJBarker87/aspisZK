import F2NightFieldEncoder
import F2NightEncoderBank
import F2NightSupportCost

/-! Charge the actual distance-filter scoring pass, including rejected messages. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisPool.AlgorithmicCircleDecoderV7 AspisWideTower
open AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisWide.GSInitialMessageCandidateFilter
open scoped BigOperators

inductive EncoderCharge where
  | products
  | additions
  | inversions

def EncoderCharge.cap : EncoderCharge → Nat
  | .products => 21540
  | .additions => 1026
  | .inversions => 1

def fieldSymbol (charge : EncoderCharge) (m : InitialMessage WideExact)
    (i : Fin 1048576) : WideExact × Nat :=
  let out := fieldInitialEncoder m i
  (out.1, match charge with
    | .products => out.2.1
    | .additions => out.2.2
    | .inversions => 1)

theorem fieldSymbol_value (charge : EncoderCharge) (m : InitialMessage WideExact)
    (i : Fin 1048576) :
    (fieldSymbol charge m i).1 = initialRuntimeEncoder m i :=
  fieldInitialEncoder_value m i

theorem fieldSymbol_le (charge : EncoderCharge) (m : InitialMessage WideExact)
    (i : Fin 1048576) : (fieldSymbol charge m i).2 ≤ charge.cap := by
  cases charge
  · exact (fieldInitialEncoder_counts_le m i).1
  · exact (fieldInitialEncoder_counts_le m i).2
  · exact Nat.le_refl _

def fieldCloseLane (charge : EncoderCharge) (received : InitialWord WideExact)
    (raw : List (List WideExact)) : CloseLane × Nat :=
  let ms := filterCandidates raw
  let scored := filterWithWork (fun m =>
    let score := countAgreement received (fieldSymbol charge m)
    (decide (38230 ≤ score.1), score.2)) ms
  ((scored.1, raw.length, ms.length * Fintype.card (Fin 1048576)), scored.2)

attribute [local irreducible] filterCandidates fieldSymbol

private theorem agreement_result {K : Type} [DecidableEq K] {n : Nat}
    (received : Fin n → K) (meter : Fin n → K × Nat) (enc : Fin n → K)
    (h : ∀ i, (meter i).1 = enc i) :
    (countAgreement received meter).1 = agreementCount received enc := by
  change agreementCount received (fun i => (meter i).1) = agreementCount received enc
  rw [funext h]

private theorem fieldAgreement_result (charge : EncoderCharge) (received : InitialWord WideExact)
    (m : InitialMessage WideExact) :
    (countAgreement received (fieldSymbol charge m)).1 =
      agreementCount received (initialRuntimeEncoder m) :=
  agreement_result received _ _ (fieldSymbol_value charge m)

private theorem fieldAgreement_le (charge : EncoderCharge) (received : InitialWord WideExact)
    (m : InitialMessage WideExact) :
    (countAgreement received (fieldSymbol charge m)).2 ≤ 1048576 * charge.cap :=
  countAgreement_le received _ _ (fieldSymbol_le charge m)

attribute [local irreducible] countAgreement

theorem fieldCloseLane_result (charge : EncoderCharge) (received : InitialWord WideExact)
    (raw : List (List WideExact)) :
    (fieldCloseLane charge received raw).1 = countClose received raw := by
  simp only [fieldCloseLane, countClose, filterWithWork_result, fieldAgreement_result]

theorem fieldCloseLane_le (charge : EncoderCharge) (received : InitialWord WideExact)
    (raw : List (List WideExact)) :
    (fieldCloseLane charge received raw).2 ≤ (countClose received raw).2.2 * charge.cap := by
  simp only [fieldCloseLane, countClose, Fintype.card_fin, Nat.mul_assoc]
  exact filterWithWork_le (fun m : InitialMessage WideExact =>
    let score := countAgreement received (fieldSymbol charge m)
    (decide (38230 ≤ score.1), score.2)) (1048576 * charge.cap)
    (fieldAgreement_le charge received) (filterCandidates raw)

def packFieldCloseBank (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact)
    (out : RootBank) : CloseBank × Nat :=
  let lanes := fun lane => fieldCloseLane charge (W lane) ((rootLane out lane).1.getD [])
  (⟨Array.ofFn (fun lane => (lanes lane).1), Array.size_ofFn⟩,
    ∑ lane : Fin 29, (lanes lane).2)

attribute [local irreducible] countClose fieldCloseLane rootLane

theorem packFieldCloseBank_result (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact)
    (out : RootBank) :
    (packFieldCloseBank charge W out).1 = materializeCloseBank W out := by
  simp only [packFieldCloseBank, materializeCloseBank, fieldCloseLane_result]

theorem packFieldCloseBank_le (charge : EncoderCharge) (W : Fin 29 → InitialWord WideExact)
    (out : RootBank) :
    (packFieldCloseBank charge W out).2 ≤
      (closeBankTotals (some (materializeCloseBank W out))).2 * charge.cap := by
  simp only [packFieldCloseBank, closeBankTotals, closeLane_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => fieldCloseLane_le charge _ _

#print axioms fieldSymbol_value
#print axioms fieldSymbol_le
#print axioms fieldCloseLane_result
#print axioms fieldCloseLane_le
#print axioms packFieldCloseBank_result
#print axioms packFieldCloseBank_le

end AspisE2E.F2Night
