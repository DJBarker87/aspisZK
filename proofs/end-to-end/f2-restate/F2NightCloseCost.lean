import F2NightRootOutput
import F2NightRootCursor

/-! Count the candidates submitted to the public-coordinate filter and the
positions tested by the following distance filter. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSConcreteReceivedWordPoints AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisWide.GSInitialMessageCandidateFilter
open AspisR1 AspisR1.GSFixedInputDecoderFamily AspisRRFastDec
open M31AcceptFiber
open scoped BigOperators
open AspisE2E.F2CountExt (literalExtractQ)
open AspisV8R15.ExactTowerBase (M31Exact)

attribute [local irreducible] RRFixedTapeRecovery.recover filterCandidates

theorem recoverLane_output_le (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : InitialWord WideExact) (H : InitialTape WideExact 149) :
    ((recoverLane interp hok W H).1.getD []).length ≤ 112 := by
  cases hr : interp (initialPoints W) with
  | none =>
    simp only [recoverLane, hr, Option.pbind_none, Option.getD_none, List.length_nil, Nat.zero_le]
  | some Q =>
    simp only [recoverLane, Option.pbind_some' hr, Option.getD_some]
    exact recovery_output_le 112 (P31^8) 149 1025 _ _ _ GSConcreteByteDecoderBank.field_card H

/-- The intermediate list is shared by the exact distance filter and its cost.
Charges are candidate occurrences and field-symbol comparisons respectively. -/
def countClose (received : InitialWord WideExact) (raw : List (List WideExact)) :
    List (InitialMessage WideExact) × (Nat × Nat) :=
  let messages := filterCandidates raw
  (messages.filter (fun m => decide (38230 ≤ agreementCount received (initialRuntimeEncoder m))),
    raw.length, messages.length * Fintype.card (Fin 1048576))

theorem countClose_result (received : InitialWord WideExact) (raw : List (List WideExact)) :
    (countClose received raw).1 = initialRuntimeCloseList received raw := rfl

theorem countClose_work (received : InitialWord WideExact) (raw : List (List WideExact)) :
    (countClose received raw).2.1 = raw.length ∧
    (countClose received raw).2.2 ≤ raw.length * 1048576 := by
  refine ⟨rfl, ?_⟩
  simp only [countClose, Fintype.card_fin]
  apply Nat.mul_le_mul_right
  unfold filterCandidates
  exact List.length_filterMap_le _ _

abbrev CloseLane := List (InitialMessage WideExact) × (Nat × Nat)

abbrev CloseBank := {out : Array CloseLane // out.size = 29}

def materializeCloseBank (W : Fin 29 → InitialWord WideExact) (out : RootBank) : CloseBank :=
  ⟨Array.ofFn (fun lane => countClose (W lane) ((rootLane out lane).1.getD [])), Array.size_ofFn⟩

def closeLane (out : CloseBank) (lane : Fin 29) : CloseLane :=
  out.val[lane.val]'(by rw [out.property]; exact lane.isLt)

theorem closeLane_eq (W : Fin 29 → InitialWord WideExact) (out : RootBank) (lane : Fin 29) :
    closeLane (materializeCloseBank W out) lane = countClose (W lane) ((rootLane out lane).1.getD []) := by
  simp only [closeLane, materializeCloseBank, Array.getElem_ofFn]

def closeBankTotals (out : Option CloseBank) : Nat × Nat :=
  match out with
  | none => (0, 0)
  | some bank =>
    (∑ lane : Fin 29, (closeLane bank lane).2.1, ∑ lane : Fin 29, (closeLane bank lane).2.2)

attribute [local irreducible] literalExtractQ materializeRootBank Bank.run countClose

theorem materialized_close_scan
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins)
    (decoded : R0P.Public M31Exact) :
    ((materializeRootBank interp hok W coins).map (materializeCloseBank W)).map
        (fun out => literalExtractQ decoded W (fun lane => (closeLane out lane).1)) =
      (Bank.run interp hok W coins).map
        (fun out => literalExtractQ decoded W (Bank.decodedLists W out)) := by
  simp only [Option.map_map, Function.comp_def, closeLane_eq, countClose_result]
  exact materializeRootBank_scan interp hok W coins decoded

theorem materialized_close_work (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    let cost := closeBankTotals ((materializeRootBank interp hok W coins).map (materializeCloseBank W))
    cost.1 ≤ 29 * 112 ∧ cost.2 ≤ 29 * (112 * 1048576) := by
  unfold materializeRootBank
  generalize M31RetryOutputFiber.actualWidePairSamplerTape 21377328 coins = tape
  cases tape with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some H =>
    simp only [Option.map_some, closeBankTotals, closeLane_eq, rootLane, Array.getElem_ofFn]
    constructor
    · calc
        _ ≤ ∑ _ : Fin 29, (112 : Nat) := Finset.sum_le_sum fun lane _ =>
          (countClose_work _ _).1.le.trans (recoverLane_output_le _ _ (W lane) _)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
    · calc
        _ ≤ ∑ _ : Fin 29, (112 * 1048576 : Nat) := Finset.sum_le_sum fun lane _ =>
          (countClose_work _ _).2.trans (Nat.mul_le_mul_right _ (recoverLane_output_le _ _ (W lane) _))
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

#print axioms recoverLane_output_le
#print axioms countClose_result
#print axioms countClose_work
#print axioms materialized_close_scan
#print axioms materialized_close_work

end AspisE2E.F2Night
