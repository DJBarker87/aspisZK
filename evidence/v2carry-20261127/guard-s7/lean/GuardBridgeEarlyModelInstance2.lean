import GuardBridgeEarlyGeometry3
import ConcreteSources

/-! Specification-side concrete source identity, usable at challengeOf22.
No search-matrix or code-refinement identity is asserted. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyModelInstance2
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.GuardBridgeEarlyGeometry3 PTOP.GuardBridgeEarlySourceChart
variable {f K E Ch : Type} [Field f] [Field K] [Field E] [Algebra f K]

theorem concrete_source_def (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : SpecAttempt.Public K E Ch 10 64 22) :
    sE pivot (ConcreteSources.aSource base 10) c =
      fullE c.order c.first pivot c.inactive c.alpha c.nodes c.w
        (ConcreteSources.aSource base 10) := rfl

theorem concrete_source_coordinate (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : SpecAttempt.Public K E Ch 10 64 22) (AddedGeometry : geo pivot c)
    (AddedLinearSourceShape : PTOP.EndLinkPivot.linearSourceShape pivot c (ConcreteSources.aSource base 10))
    (k : K ≃ₗ[f] (Fin 4 → f)) (a : ConcreteSources.A base 10)
    (j : Fin 271) (h : Fin 4) :
    coordinates_of_geo pivot c AddedGeometry k (sE pivot (ConcreteSources.aSource base 10) c a)
      (PTOP.GuardBridgeEarlyLimbs.limbIndex j h) =
      k (PTOP.GuardBridgeEarlyFlatten3.pack
        (sourceInitial pivot (ConcreteSources.aSource base 10) c a, fun i =>
          PTOP.GuardBridgeEarlyChartCore2.tail
            (honestRounds (canonicalEncode c.nodes) 10 c.alpha
              (sourceOracle pivot (ConcreteSources.aSource base 10) c a) i)) j) h := by
  exact source_coordinate (two_nonzero_of_geo pivot c AddedGeometry) pivot
    (ConcreteSources.aSource base 10) c AddedLinearSourceShape k a j h

#print axioms concrete_source_def
#print axioms concrete_source_coordinate
end PTOP.GuardBridgeEarlyModelInstance2
