import FieldInstance54e
import ComposeFinal52bP

noncomputable section
namespace PTOP.Satisfier
open PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
set_option autoImplicit false

/-- Pure field core, separated from every concrete tower and domain constant. -/
theorem geometry_of_coordinates {K L : Type} [Field K] [Field L]
    (g : PTOP.SpecAttempt.Public K L (SemanticChallenges22 K) 10 64 22)
    (S : Subfield K) (q : Nat → K × K)
    (hq : ∀ n, (q n).1 ∈ S ∧ (q n).2 ∈ S) :
    PTOP.ComposeFinal52P.GeoPoint52 g S q := by
  intro n _ s j
  exact FieldInstance54e.circleFibre_mem S
    (coefficient g.order (Pi.single (g.order j) 1))
    (fun i => FieldInstance54e.coefficient_single_mem S g.order j i)
    (q n).1 (q n).2 (hq n).1 (hq n).2 s

#print axioms geometry_of_coordinates
end PTOP.Satisfier
end
