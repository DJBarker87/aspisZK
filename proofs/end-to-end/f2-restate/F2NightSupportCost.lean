import GSRuntimeInitialJointKeepCore

/-! A short-circuit lane scan for each support coordinate. The charge counts
field equality tests and the associated encoded-symbol requests. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSRuntimeInitialJointKeepCore

def countLaneTests {I : Type} (testLane : I → Bool) : List I → Bool × Nat
  | [] => (true, 0)
  | lane :: rest =>
    if testLane lane then
      let next := countLaneTests testLane rest
      (next.1, next.2 + 1)
    else (false, 1)

theorem countLaneTests_first_mismatch :
    countLaneTests (fun b : Bool => b) [false, true] = (false, 1) := rfl

theorem countLaneTests_result {I : Type} (testLane : I → Bool) (lanes : List I) :
    (countLaneTests testLane lanes).1 = lanes.all testLane := by
  induction lanes with
  | nil => rfl
  | cons lane rest ih => cases h : testLane lane <;> simp [countLaneTests, h, ih]

theorem countLaneTests_work {I : Type} (testLane : I → Bool) (lanes : List I) :
    (countLaneTests testLane lanes).2 ≤ lanes.length := by
  induction lanes with
  | nil => exact Nat.le_refl _
  | cons lane rest ih =>
    cases h : testLane lane <;> simp only [countLaneTests, h, Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    · omega
    · omega

/-- Count predicate work on every occurrence, preserving filter order and multiplicity. -/
def filterWithWork {I : Type} (test : I → Bool × Nat) : List I → List I × Nat
  | [] => ([], 0)
  | x :: xs =>
    let row := test x
    let rest := filterWithWork test xs
    (if row.1 then x :: rest.1 else rest.1, row.2 + rest.2)

theorem filterWithWork_result {I : Type} (test : I → Bool × Nat) (xs : List I) :
    (filterWithWork test xs).1 = xs.filter (fun x => (test x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (test x).1 <;> simp [filterWithWork, h, ih]

theorem filterWithWork_le {I : Type} (test : I → Bool × Nat) (cap : Nat)
    (hcap : ∀ x, (test x).2 ≤ cap) (xs : List I) :
    (filterWithWork test xs).2 ≤ xs.length * cap := by
  induction xs with
  | nil => simp [filterWithWork]
  | cons x xs ih =>
    simp only [filterWithWork, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (hcap x) ih).trans_eq (Nat.add_comm _ _)

def selectedLanes (S : Finset (Fin 29)) : List (Fin 29) :=
  (List.finRange 29).filter fun lane => decide (lane ∈ S)

theorem mem_selectedLanes (S : Finset (Fin 29)) (lane : Fin 29) :
    lane ∈ selectedLanes S ↔ lane ∈ S := by
  simp [selectedLanes]

theorem selectedLanes_length (S : Finset (Fin 29)) :
    (selectedLanes S).length = S.card := by
  have h : (selectedLanes S).toFinset = S := by
    ext lane
    simp [mem_selectedLanes]
  calc
    (selectedLanes S).length = (selectedLanes S).toFinset.card :=
      (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm
    _ = S.card := congrArg Finset.card h

def countCoordinates {n : Nat} (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool) : List (Fin n) × Nat :=
  let lanes := selectedLanes S
  filterWithWork (fun x => countLaneTests (agree x) lanes) (List.finRange n)

private theorem countCoordinates_result {n : Nat} (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool) :
    (countCoordinates S agree).1 =
      (List.finRange n).filter (fun x => (selectedLanes S).all (agree x)) := by
  simp only [countCoordinates, filterWithWork_result, countLaneTests_result]

private theorem countCoordinates_set {n : Nat} (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool) :
    (countCoordinates S agree).1.toFinset =
      Finset.univ.filter (fun x => ∀ lane, lane ∈ S → agree x lane = true) := by
  rw [countCoordinates_result]
  ext x
  simp [List.all_eq_true, mem_selectedLanes]

private theorem countCoordinates_card {n : Nat} (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool) :
    (countCoordinates S agree).1.length =
      (Finset.univ.filter (fun x => ∀ lane, lane ∈ S → agree x lane = true)).card := by
  rw [← countCoordinates_set]
  apply (List.toFinset_card_of_nodup _).symm
  rw [countCoordinates_result]
  exact (List.nodup_finRange _).filter _

private theorem countCoordinates_work {n : Nat} (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool) :
    (countCoordinates S agree).2 ≤ n * S.card := by
  unfold countCoordinates
  simpa only [List.length_finRange] using
    filterWithWork_le (fun x => countLaneTests (agree x) (selectedLanes S))
      S.card (fun x => (countLaneTests_work _ _).trans_eq (selectedLanes_length S))
      (List.finRange n)

private theorem countCoordinates_work_le {n : Nat} (S : Finset (Fin 29))
    (agree : Fin n → Fin 29 → Bool) :
    (countCoordinates S agree).2 ≤ n * 29 := by
  have h : S.card ≤ 29 := S.card_le_univ.trans_eq (Fintype.card_fin 29)
  exact (countCoordinates_work S agree).trans (Nat.mul_le_mul_left n h)

attribute [local irreducible] countCoordinates

def checkSupportThreshold {n : Nat} (threshold : Nat)
    (row : List (Fin n) × Nat) : Bool × Nat :=
  (decide (threshold ≤ row.1.length), row.2)

private theorem checkSupportThreshold_work {n threshold cap : Nat}
    (row : List (Fin n) × Nat) (h : row.2 ≤ cap) :
    (checkSupportThreshold threshold row).2 ≤ cap := h

variable [DecidableEq WideExact]

def countSelectedSupport (enc : InitialMessage WideExact → InitialWord WideExact)
    (S : Finset (Fin 29)) (W : Fin 29 → InitialWord WideExact)
    (t : Fin 29 → InitialMessage WideExact) : List (Fin 1048576) × Nat :=
  countCoordinates S fun x lane => decide (W lane x = enc (t lane) x)

theorem countSelectedSupport_set (enc : InitialMessage WideExact → InitialWord WideExact)
    (S : Finset (Fin 29)) (W : Fin 29 → InitialWord WideExact)
    (t : Fin 29 → InitialMessage WideExact) :
    (countSelectedSupport enc S W t).1.toFinset = runtimeSelectedSupport enc S W t := by
  simp only [countSelectedSupport, countCoordinates_set, decide_eq_true_eq, runtimeSelectedSupport]

theorem countSelectedSupport_card (enc : InitialMessage WideExact → InitialWord WideExact)
    (S : Finset (Fin 29)) (W : Fin 29 → InitialWord WideExact)
    (t : Fin 29 → InitialMessage WideExact) :
    (countSelectedSupport enc S W t).1.length = (runtimeSelectedSupport enc S W t).card := by
  simp only [countSelectedSupport, countCoordinates_card, decide_eq_true_eq, runtimeSelectedSupport]

theorem countSelectedSupport_work (enc : InitialMessage WideExact → InitialWord WideExact)
    (S : Finset (Fin 29)) (W : Fin 29 → InitialWord WideExact)
    (t : Fin 29 → InitialMessage WideExact) :
    (countSelectedSupport enc S W t).2 ≤ 1048576 * S.card :=
  countCoordinates_work S _

def countSupportKeep (enc : InitialMessage WideExact → InitialWord WideExact)
    (W : Fin 29 → InitialWord WideExact) (S : Finset (Fin 29))
    (t : Fin 29 → InitialMessage WideExact) : Bool × Nat :=
  checkSupportThreshold 38230 (countSelectedSupport enc S W t)

theorem countSupportKeep_result (enc : InitialMessage WideExact → InitialWord WideExact)
    (W : Fin 29 → InitialWord WideExact) (S : Finset (Fin 29))
    (t : Fin 29 → InitialMessage WideExact) :
    (countSupportKeep enc W S t).1 = runtimeKeep enc W S t := by
  simp only [countSupportKeep, checkSupportThreshold, countSelectedSupport_card, runtimeKeep]

theorem countSupportKeep_work (enc : InitialMessage WideExact → InitialWord WideExact)
    (W : Fin 29 → InitialWord WideExact) (S : Finset (Fin 29))
    (t : Fin 29 → InitialMessage WideExact) :
    (countSupportKeep enc W S t).2 ≤ 1048576 * 29 :=
  checkSupportThreshold_work (countSelectedSupport enc S W t)
    (countCoordinates_work_le S (fun x lane => decide (W lane x = enc (t lane) x)))

#print axioms countLaneTests_result
#print axioms countLaneTests_work
#print axioms filterWithWork_result
#print axioms filterWithWork_le
#print axioms countSelectedSupport_set
#print axioms countSelectedSupport_card
#print axioms countSelectedSupport_work
#print axioms countSupportKeep_result
#print axioms countSupportKeep_work
#print axioms countLaneTests_first_mismatch

end AspisE2E.F2Night
