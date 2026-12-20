import F2NightFullNumerator
import F2NightNumeratorSupport

/-! The distance and support passes consume the full prepared numerator. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisWide.GSInitialMessageCandidateFilter
open scoped BigOperators

abbrev NumeratorBuilder := InitialMessage WideExact → CPolynomial WideExact × Nat

def BasisCharge.fullCap : BasisCharge → Nat
  | .products => 270011906
  | .additions => 270800386

def fullNumeratorBuilder (basis minus plus : Array (CPolynomial WideExact)) (charge : BasisCharge) :
    NumeratorBuilder := fun m =>
  let out := fullNumeratorWork basis minus plus m
  (out.1, match charge with | .products => out.2.1 | .additions => out.2.2)

def sharedFullNumerator (charge : BasisCharge) : NumeratorBuilder :=
  let tables := initialLiftTables WideExact
  fullNumeratorBuilder initialBasisTable tables.1.1 tables.2.1 charge

attribute [local irreducible] fullNumeratorWork initialLiftTables initialBasisTable

theorem sharedFullNumerator_spec (charge : BasisCharge) (m : InitialMessage WideExact) :
    (sharedFullNumerator charge m).1 = encodeInitialC m ∧
      (sharedFullNumerator charge m).2 ≤ charge.fullCap := by
  obtain ⟨hv, _, hp, ha⟩ := fullNumeratorWork_spec m
  cases charge <;> exact ⟨hv, by first | exact hp | exact ha⟩

section Passes
variable (build : NumeratorBuilder)

private theorem preparedSymbol_of_value
    (hv : ∀ m, (build m).1 = encodeInitialC m) (m : InitialMessage WideExact) :
    preparedSymbol (build m).1 = initialRuntimeEncoder m := by
  rw [hv m]
  rfl

attribute [local irreducible] preparedSymbol countLaneTests filterWithWork
  countJoint meterJoint meterMerge countClose rootLane filterCandidates checkSupportThreshold

def fullNumeratorScore (received : InitialWord WideExact) (m : InitialMessage WideExact) :
    Bool × Nat :=
  let out := build m
  (decide (38230 ≤ agreementCount received (preparedSymbol out.1)), out.2)

def fullNumeratorLane (received : InitialWord WideExact)
    (raw : List (List WideExact)) : CloseLane × Nat :=
  let ms := filterCandidates raw
  let scored := filterWithWork (fullNumeratorScore build received) ms
  ((scored.1, raw.length, ms.length * Fintype.card (Fin 1048576)), scored.2)

theorem fullNumeratorLane_spec (cap : Nat)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (hc : ∀ m, (build m).2 ≤ cap)
    (received : InitialWord WideExact) (raw : List (List WideExact)) :
    (fullNumeratorLane build received raw).1 = countClose received raw ∧
      (fullNumeratorLane build received raw).2 ≤ (filterCandidates raw).length * cap := by
  constructor
  · simp only [fullNumeratorLane, countClose, filterWithWork_result, fullNumeratorScore,
      preparedSymbol_of_value build hv]
  · exact filterWithWork_le _ cap hc _

def fullNumeratorBank (W : Fin 29 → InitialWord WideExact) (out : RootBank) : CloseBank × Nat :=
  let lanes := fun lane => fullNumeratorLane build (W lane) ((rootLane out lane).1.getD [])
  (⟨Array.ofFn (fun lane => (lanes lane).1), Array.size_ofFn⟩, ∑ lane : Fin 29, (lanes lane).2)

attribute [local irreducible] fullNumeratorLane

theorem fullNumeratorBank_spec (cap : Nat)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (hc : ∀ m, (build m).2 ≤ cap)
    (W : Fin 29 → InitialWord WideExact) (out : RootBank) :
    (fullNumeratorBank build W out).1 = materializeCloseBank W out ∧
      (fullNumeratorBank build W out).2 ≤
        (closeBankTotals (some (materializeCloseBank W out))).1 * cap := by
  constructor
  · simp only [fullNumeratorBank, materializeCloseBank, (fullNumeratorLane_spec build cap hv hc _ _).1]
  · simp only [fullNumeratorBank, closeBankTotals, closeLane_eq, countClose, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro lane _
    refine (fullNumeratorLane_spec build cap hv hc _ _).2.trans (Nat.mul_le_mul_right _ ?_)
    unfold filterCandidates
    exact List.length_filterMap_le _ _

private theorem laneTests_map {I J : Type} (f : I → J) (test : J → Bool) (xs : List I) :
    countLaneTests test (xs.map f) = countLaneTests (fun i => test (f i)) xs := by
  induction xs with
  | nil => simp only [List.map_nil, countLaneTests]
  | cons x xs ih => rw [List.map_cons, countLaneTests, countLaneTests, ih]

private theorem sum_map_le {I : Type} (xs : List I) (f : I → Nat) (cap : Nat)
    (hc : ∀ i, f i ≤ cap) : (xs.map f).sum ≤ xs.length * cap := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (hc x) ih).trans_eq (Nat.add_comm _ _)

/-- Prepare each selected lane once per tested tuple. Consume the prepared
polynomials in the same order as the short-circuit support comparisons. -/
def fullNumeratorSupport (W : Fin 29 → InitialWord WideExact) (S : Finset (Fin 29))
    (t : InitialTuple) : (Bool × Nat) × Nat :=
  let prepared := (selectedLanes S).map (fun lane => (lane, build (t lane)))
  let cmp := fun i : Fin 1048576 =>
    countLaneTests (fun row => decide (W row.1 i = preparedSymbol row.2.1 i)) prepared
  (checkSupportThreshold 38230 (filterWithWork cmp (List.finRange 1048576)),
    (prepared.map fun row => row.2.2).sum)

theorem fullNumeratorSupport_spec (cap : Nat)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (hc : ∀ m, (build m).2 ≤ cap)
    (W : Fin 29 → InitialWord WideExact) (S : Finset (Fin 29)) (t : InitialTuple) :
    (fullNumeratorSupport build W S t).1 = supportTest W S t ∧
      (fullNumeratorSupport build W S t).2 ≤ S.card * cap := by
  constructor
  · simp only [fullNumeratorSupport, laneTests_map, preparedSymbol_of_value build hv,
      countSupportKeep, countSelectedSupport, countCoordinates]
  · simp only [fullNumeratorSupport, List.map_map, Function.comp_def, ← selectedLanes_length S]
    exact sum_map_le _ _ cap (fun lane => hc (t lane))

def fullNumeratorJoint (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) : List InitialTuple × Nat :=
  meterMerge (fun S t =>
    let out := fullNumeratorSupport build W S t
    (out.1.1, out.2)) decoded ∅ [0] (List.finRange 29)

attribute [local irreducible] fullNumeratorSupport

theorem fullNumeratorJoint_spec (cap : Nat)
    (hv : ∀ m, (build m).1 = encodeInitialC m) (hc : ∀ m, (build m).2 ≤ cap)
    (W : Fin 29 → InitialWord WideExact) (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (fullNumeratorJoint build W decoded).1 = (meterJoint W decoded).1 ∧
      (fullNumeratorJoint build W decoded).2 ≤ (countJoint W decoded).2 * (29 * cap) := by
  have hresult :
      (fun S t => (fullNumeratorSupport build W S t).1.1) = releasedKeep W := by
    funext S t
    rw [(fullNumeratorSupport_spec build cap hv hc W S t).1]
    exact countSupportKeep_result _ W S t
  have hwork (S : Finset (Fin 29)) (t : InitialTuple) :
      (fullNumeratorSupport build W S t).2 ≤ 29 * cap :=
    (fullNumeratorSupport_spec build cap hv hc W S t).2.trans
      (Nat.mul_le_mul_right _ (S.card_le_univ.trans_eq (Fintype.card_fin 29)))
  constructor
  · rw [meterJoint_result, fullNumeratorJoint, meterMerge_result]
    simp only [hresult, countJoint]
  · have h := meterMerge_work (fun S t =>
        let out := fullNumeratorSupport build W S t
        (out.1.1, out.2)) (29 * cap) hwork decoded ∅ [0] (List.finRange 29)
    simpa only [fullNumeratorJoint, hresult, countJoint] using h

end Passes

#print axioms sharedFullNumerator_spec
#print axioms fullNumeratorLane_spec
#print axioms fullNumeratorBank_spec
#print axioms fullNumeratorSupport_spec
#print axioms fullNumeratorJoint_spec

end AspisE2E.F2Night
