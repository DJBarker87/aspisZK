import GuardBridgeEarlyLimbs
import EndLinkPivot

/-! Normalize the actual specification producer, under its retained source
shape. This does not identify the frozen coverage_semantics polynomial. -/
noncomputable section
namespace PTOP.GuardBridgeEarlySourceChart
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.GuardBridgeEarlyChartCore2 PTOP.GuardBridgeEarlyChart2
open PTOP.GuardBridgeEarlyLimbs PTOP.GuardBridgeEarlyFlatten3
variable {f K E A Ch : Type*} [Field f] [Field K] [Field E] [Algebra f K]
  [AddCommGroup A] {n m nq : Nat}

/-- Any boundary-consistent record normalizes to its own tail coefficients. -/
theorem tailChart_freeChart (alpha : Fin n → K) (r : K) (p : Rounds K n)
    (hp : boundaries n alpha r p=0) :
    tailChart n alpha (freeChart (r,p))=(r,fun i => tail (p i)) := by
  change (r,fun i => tail (decodeRounds n alpha r (fun j => ((p j).1,(p j).2.2)) i))=_
  rw [decode_unique n alpha r p hp]

/-- The oracle and initial claim on precisely the actual balanced a-source. -/
def sourceOracle (pivot : Fin n → Bool) (aSource : A →+ Columns K n)
    (c : SpecAttempt.Public K E Ch n m nq) (a : A) : List K → K :=
  linearOracle c.w (extraCoefficients c.order c.first)
    (aColumns (balanceColumnsAt pivot c.inactive (aSource a)))

def sourceInitial (pivot : Fin n → Bool) (aSource : A →+ Columns K n)
    (c : SpecAttempt.Public K E Ch n m nq) (a : A) : K :=
  row14 c.w (extraCoefficients c.order c.first)
    (aColumns (balanceColumnsAt pivot c.inactive (aSource a)))

theorem tailChart_sE (pivot : Fin n → Bool) (aSource : A →+ Columns K n)
    (c : SpecAttempt.Public K E Ch n m nq)
    (AddedLinearSourceShape : PTOP.EndLinkPivot.linearSourceShape pivot c aSource)
    (a : A) :
    tailChart n c.alpha (sE pivot aSource c a) =
      (sourceInitial pivot aSource c a,fun i => tail
        (honestRounds (canonicalEncode c.nodes) n c.alpha
          (sourceOracle pivot aSource c a) i)) := by
  apply tailChart_freeChart
  exact honest_boundaries (canonicalEncode c.nodes) n c.alpha _
    (AddedLinearSourceShape a)

/-- Exact limb statement for the actual specification-side source producer.
Only the existing source-shape premise and explicitly ADDED nonzero two are
used. The unproved native polynomial attachment is not a premise here. -/
theorem source_coordinate (AddedTwoNonzero : (2 : K) ≠ 0)
    (pivot : Fin 10 → Bool) (aSource : A →+ Columns K 10)
    (c : SpecAttempt.Public K E Ch 10 64 22)
    (AddedLinearSourceShape : PTOP.EndLinkPivot.linearSourceShape pivot c aSource)
    (k : K ≃ₗ[f] (Fin 4 → f)) (a : A) (j : Fin 271) (h : Fin 4) :
    earlySearchCoordinates AddedTwoNonzero c.alpha k (sE pivot aSource c a)
      (limbIndex j h) =
      k (pack (sourceInitial pivot aSource c a,fun i => tail
        (honestRounds (canonicalEncode c.nodes) 10 c.alpha
          (sourceOracle pivot aSource c a) i)) j) h := by
  rw [early_coordinate,tailChart_sE pivot aSource c AddedLinearSourceShape a]

#print axioms tailChart_freeChart
#print axioms tailChart_sE
#print axioms source_coordinate
end PTOP.GuardBridgeEarlySourceChart
