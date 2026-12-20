import F2NightPreparedEval

/-! Evaluate the same prepared numerator in the distance and support passes.
Keep preparation and symbol arithmetic in separate counters. -/
set_option autoImplicit false
set_option maxHeartbeats 125000

noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisWide.GSInitialMessageCandidateFilter

private theorem preparedSymbol_reference (m : InitialMessage WideExact) :
    preparedSymbol (encodeInitialC m) = initialRuntimeEncoder m := rfl

attribute [local irreducible] preparedEvalSymbol countAgreement agreementCount
  filterCandidates fieldSymbol encodeInitialC initialRuntimeEncoder initialRuntimePoint preparedSymbol

private theorem agreementValue {A : Type} [DecidableEq A] {n : Nat}
    (received : Fin n → A) (f : Fin n → A × Nat) :
    (countAgreement received f).1 = agreementCount received (fun i => (f i).1) := by
  unfold countAgreement agreementCount
  rfl

/-- Filter once, accumulating both counters even for rejected entries. -/
def filterPrepared {A : Type} (test : A → Bool × Nat × Nat) : List A → List A × Nat × Nat
  | [] => ([], 0, 0)
  | x :: xs =>
    let row := test x
    let rest := filterPrepared test xs
    (if row.1 then x :: rest.1 else rest.1, row.2.1 + rest.2.1, row.2.2 + rest.2.2)

theorem filterPrepared_projections {A : Type} (test : A → Bool × Nat × Nat) (xs : List A) :
    ((filterPrepared test xs).1, (filterPrepared test xs).2.1) =
      filterWithWork (fun x => ((test x).1, (test x).2.1)) xs ∧
    ((filterPrepared test xs).1, (filterPrepared test xs).2.2) =
      filterWithWork (fun x => ((test x).1, (test x).2.2)) xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have first := ih.1
    have second := ih.2
    constructor
    · simpa only [filterPrepared, filterWithWork] using congrArg
        (fun acc => (if (test x).1 then x :: acc.1 else acc.1, (test x).2.1 + acc.2)) first
    · simpa only [filterPrepared, filterWithWork] using congrArg
        (fun acc => (if (test x).1 then x :: acc.1 else acc.1, (test x).2.2 + acc.2)) second

def preparedEvalScore (build : NumeratorBuilder) (charge : EncoderCharge)
    (received : InitialWord WideExact) (m : InitialMessage WideExact) : Bool × Nat × Nat :=
  let p := build m
  let score := countAgreement received (preparedEvalSymbol charge p.1)
  (decide (38230 ≤ score.1), p.2, score.2)

private theorem preparedEvalScore_projections (build : NumeratorBuilder)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (charge : EncoderCharge)
    (received : InitialWord WideExact) (m : InitialMessage WideExact) :
    ((preparedEvalScore build charge received m).1, (preparedEvalScore build charge received m).2.1) =
      fullNumeratorScore build received m ∧
    ((preparedEvalScore build charge received m).1, (preparedEvalScore build charge received m).2.2) =
      (let score := countAgreement received (fieldSymbol charge m)
       (decide (38230 ≤ score.1), score.2)) := by
  have he : preparedEvalScore build charge received m =
      (let score := countAgreement received (fieldSymbol charge m)
       (decide (38230 ≤ score.1), (build m).2, score.2)) :=
    congrArg (fun f : Fin 1048576 → WideExact × Nat =>
      let score := countAgreement received f
      (decide (38230 ≤ score.1), (build m).2, score.2))
      (funext (preparedEvalSymbol_eq build hv charge m))
  refine ⟨(congrArg (fun v : Bool × Nat × Nat => (v.1, v.2.1)) he).trans ?_,
    congrArg (fun v : Bool × Nat × Nat => (v.1, v.2.2)) he⟩
  have h : (fun i => (fieldSymbol charge m i).1) = preparedSymbol (build m).1 :=
    (funext (fieldSymbol_value charge m)).trans ((congrArg preparedSymbol (hv m)).trans
      (preparedSymbol_reference m)).symm
  exact congrArg (fun n : Nat => (decide (38230 ≤ n), (build m).2))
    ((agreementValue received (fieldSymbol charge m)).trans (congrArg (agreementCount received) h))

def preparedEvalCloseLane (build : NumeratorBuilder) (charge : EncoderCharge)
    (received : InitialWord WideExact) (raw : List (List WideExact)) : CloseLane × Nat × Nat :=
  let ms := filterCandidates raw
  let scored := filterPrepared (preparedEvalScore build charge received) ms
  ((scored.1, raw.length, ms.length * Fintype.card (Fin 1048576)), scored.2)

theorem preparedEvalCloseLane_projections (build : NumeratorBuilder)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (charge : EncoderCharge)
    (received : InitialWord WideExact) (raw : List (List WideExact)) :
    ((preparedEvalCloseLane build charge received raw).1,
      (preparedEvalCloseLane build charge received raw).2.1) = fullNumeratorLane build received raw ∧
    ((preparedEvalCloseLane build charge received raw).1,
      (preparedEvalCloseLane build charge received raw).2.2) = fieldCloseLane charge received raw := by
  obtain ⟨hp, he⟩ := filterPrepared_projections
    (preparedEvalScore build charge received) (filterCandidates raw)
  rw [funext (fun m => (preparedEvalScore_projections build hv charge received m).1)] at hp
  rw [funext (fun m => (preparedEvalScore_projections build hv charge received m).2)] at he
  constructor
  · exact congrArg (fun v : List (InitialMessage WideExact) × Nat =>
      ((v.1, raw.length, (filterCandidates raw).length * Fintype.card (Fin 1048576)), v.2)) hp
  · exact congrArg (fun v : List (InitialMessage WideExact) × Nat =>
      ((v.1, raw.length, (filterCandidates raw).length * Fintype.card (Fin 1048576)), v.2)) he

#print axioms filterPrepared_projections
#print axioms preparedEvalCloseLane_projections

end AspisE2E.F2Night
