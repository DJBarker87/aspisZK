import SatPureDegree
import SatDegreeCore

noncomputable section
namespace PTOP.Satisfier
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] m31PrimeFact cm31Rootless qm31Rootless

/-- All pointwise representation fields come from the code-attached joins.
The auxiliary coefficient array represents arbitrary model coefficients. -/
def nativeLineRepresentation {L : Type} [Field L] (base : Subfield QM31Exact)
    (sp : I3.DigestPublic)
    (pub : PTOP.SpecAttempt.Public QM31Exact L (SemanticChallenges22 QM31Exact) 10 64 22)
    (hw : I3.PublicWeightsOnPoints42 pub.w) (hs : I3.PublicShiftCoordinates42 pub.shift) :
    LineRepresentation base (I3.terminalTransport42 base (I3.canonicalEmbedding42 base)) sp pub where
  challenge := I3.emittedChallenge42 pub.challenge pub.eta
  eta := I3.emittedRep42 pub.eta
  coefficients columns := extraRepresentation (extraCoefficients pub.order pub.first) (columns 28)
  encode := I3.encodeColumns42
  etaLaw := I3.eta_encoding42 pub.eta
  terminalLaw := I3.terminal_match42 base _ sp pub _ I3.encodeColumns42
    (I3.terminalChallenge42_canonical base (I3.canonicalEmbedding42 base) pub)
    (I3.terminalClaims42_of_shift pub hs)
  coefficientLaw columns := extraRepresentation_cell _ (columns 28)
  weightLaw point hlen coord x hc := I3.maskWeights42_on_points pub.w hw point hlen coord x hc
  claimLaw := I3.maskClaims42_canonical

/-- Universal degree with no platform or native suffix-enumeration premise. -/
theorem degree_platform_free {L : Type} [Field L] (base : Subfield QM31Exact)
    (sp : I3.DigestPublic)
    (pub : PTOP.SpecAttempt.Public QM31Exact L (SemanticChallenges22 QM31Exact) 10 64 22)
    (hw : I3.PublicWeightsOnPoints42 pub.w) (hs : I3.PublicShiftCoordinates42 pub.shift) :
    PTOP.SpecAttemptPivot.terminalDegree
      (I3.terminal40 (I3.terminalTransport42 base (I3.canonicalEmbedding42 base)) sp) pub :=
  degree_of_line_representation base _ sp pub (nativeLineRepresentation base sp pub hw hs)

#print axioms degree_platform_free
end PTOP.Satisfier
end
