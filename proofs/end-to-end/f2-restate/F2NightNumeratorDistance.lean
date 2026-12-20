import F2NightNumeratorBasis
import F2NightFieldDistance

/-! Reuse the exact numerator across all coordinates of each distance score. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisWide.GSInitialMessageCandidateFilter
open scoped BigOperators

inductive BasisCharge where
  | products
  | additions

def BasisCharge.cap : BasisCharge → Nat
  | .products => 262656
  | .additions => 525310

/-- Return the actual numerator, charged for both message-dependent basis folds.
The lifts and final polynomial operations have separate costs. -/
def preparedNumerator (table : Array (CPolynomial WideExact)) (m : InitialMessage WideExact) :
    CPolynomial WideExact × Nat × Nat :=
  let even := basisFoldWork (fun i => table.getD i 0) 511 (evenV m)
  let odd := basisFoldWork (fun i => table.getD i 0) 511 (oddV m)
  (expandTwoC (fractionalLiftC 512 even.1) +
      (CPolynomial.C (2 : WideExact) * CPolynomial.X) * expandTwoC (fractionalLiftC 511 odd.1),
    even.2.1 + odd.2.1, even.2.2 + odd.2.2)

attribute [local irreducible] basisFoldWork encodeBasis

theorem preparedNumerator_spec (m : InitialMessage WideExact) :
    let out := preparedNumerator initialBasisTable m
    out.1 = encodeInitialC m ∧ out.2.1 ≤ BasisCharge.products.cap ∧
      out.2.2 ≤ BasisCharge.additions.cap := by
  obtain ⟨he, hep, hea⟩ := initialBasisFoldWork (evenV m)
  obtain ⟨ho, hop, hoa⟩ := initialBasisFoldWork (oddV m)
  simp only [preparedNumerator, encodeInitialC, he, ho, true_and, BasisCharge.cap]
  exact ⟨Nat.add_le_add hep hop, Nat.add_le_add hea hoa⟩

def preparedSymbol (p : CPolynomial WideExact) (i : Fin 1048576) : WideExact :=
  ((1 + (initialRuntimePoint i) ^ 2) ^ 512)⁻¹ * p.eval (initialRuntimePoint i)

theorem preparedSymbol_value (m : InitialMessage WideExact) :
    preparedSymbol (preparedNumerator initialBasisTable m).1 = initialRuntimeEncoder m := by
  rw [(preparedNumerator_spec m).1]
  rfl

attribute [local irreducible] preparedSymbol preparedNumerator agreementCount filterCandidates

/-- Construct one numerator for each message submitted to the full distance score. -/
def numeratorScore (table : Array (CPolynomial WideExact)) (charge : BasisCharge)
    (received : InitialWord WideExact) (m : InitialMessage WideExact) : Bool × Nat :=
  let out := preparedNumerator table m
  let cost := match charge with
    | .products => out.2.1
    | .additions => out.2.2
  (decide (38230 ≤ agreementCount received (preparedSymbol out.1)), cost)

theorem numeratorScore_result (charge : BasisCharge) (received : InitialWord WideExact)
    (m : InitialMessage WideExact) :
    (numeratorScore initialBasisTable charge received m).1 =
      decide (38230 ≤ agreementCount received (initialRuntimeEncoder m)) := by
  simp only [numeratorScore, preparedSymbol_value]

theorem numeratorScore_le (charge : BasisCharge) (received : InitialWord WideExact)
    (m : InitialMessage WideExact) :
    (numeratorScore initialBasisTable charge received m).2 ≤ charge.cap := by
  cases charge
  · exact (preparedNumerator_spec m).2.1
  · exact (preparedNumerator_spec m).2.2

def numeratorCloseLane (table : Array (CPolynomial WideExact)) (charge : BasisCharge)
    (received : InitialWord WideExact) (raw : List (List WideExact)) : CloseLane × Nat :=
  let ms := filterCandidates raw
  let scored := filterWithWork (numeratorScore table charge received) ms
  ((scored.1, raw.length, ms.length * Fintype.card (Fin 1048576)), scored.2)

theorem numeratorCloseLane_result (charge : BasisCharge) (received : InitialWord WideExact)
    (raw : List (List WideExact)) :
    (numeratorCloseLane initialBasisTable charge received raw).1 = countClose received raw := by
  simp only [numeratorCloseLane, countClose, filterWithWork_result, numeratorScore_result]

theorem numeratorCloseLane_le (charge : BasisCharge) (received : InitialWord WideExact)
    (raw : List (List WideExact)) :
    (numeratorCloseLane initialBasisTable charge received raw).2 ≤
      (filterCandidates raw).length * charge.cap :=
  filterWithWork_le _ _ (numeratorScore_le charge received) _

attribute [local irreducible] numeratorCloseLane rootLane

def numeratorCloseBank (table : Array (CPolynomial WideExact)) (charge : BasisCharge)
    (W : Fin 29 → InitialWord WideExact) (out : RootBank) : CloseBank × Nat :=
  let lanes := Array.ofFn fun lane : Fin 29 =>
    numeratorCloseLane table charge (W lane) ((rootLane out lane).1.getD [])
  (⟨lanes.map Prod.fst, by simp [lanes]⟩, (lanes.map Prod.snd).toList.sum)

theorem numeratorCloseBank_result (charge : BasisCharge) (W : Fin 29 → InitialWord WideExact)
    (out : RootBank) :
    (numeratorCloseBank initialBasisTable charge W out).1 = materializeCloseBank W out := by
  simp only [numeratorCloseBank, Array.map_ofFn, Function.comp_def, numeratorCloseLane_result,
    materializeCloseBank]

theorem numeratorCloseBank_le (charge : BasisCharge) (W : Fin 29 → InitialWord WideExact)
    (out : RootBank) :
    (numeratorCloseBank initialBasisTable charge W out).2 ≤
      (closeBankTotals (some (materializeCloseBank W out))).1 * charge.cap := by
  have h (lane : Fin 29) :
      (numeratorCloseLane initialBasisTable charge (W lane) ((rootLane out lane).1.getD [])).2 ≤
        ((rootLane out lane).1.getD []).length * charge.cap := by
    refine (numeratorCloseLane_le charge _ _).trans (Nat.mul_le_mul_right _ ?_)
    unfold filterCandidates
    exact List.length_filterMap_le _ _
  simp only [numeratorCloseBank, closeBankTotals, closeLane_eq, countClose, Array.map_ofFn,
    Array.toList_ofFn, Function.comp_def, List.sum_ofFn, Finset.sum_mul]
  exact Finset.sum_le_sum fun lane _ => h lane

#print axioms preparedNumerator_spec
#print axioms preparedSymbol_value
#print axioms numeratorCloseLane_result
#print axioms numeratorCloseLane_le
#print axioms numeratorCloseBank_result
#print axioms numeratorCloseBank_le

end AspisE2E.F2Night
