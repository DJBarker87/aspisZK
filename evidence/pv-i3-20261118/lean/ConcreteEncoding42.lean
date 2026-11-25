import ClaimEncoding42
import MaskEncoding42b
import CoefficientEncoding42
import SuffixEnumeration42b
import CanonicalEmbedding42
import OracleEncoding42
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local instance] AspisV8R15.ExactTowerBase.m31PrimeFact AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local irreducible] encodeColumns42 emittedCoefficients42 sampledPoint42

/-- All encoding and field fields are derived from definitions, except the
three explicitly ADDED statements about w, shift, and order/first. -/
def canonicalOracleEncoding42 {E : Type} [Field E] (base : Subfield QM31Exact) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (platform : I1.PlatformWord64) (variant : transport.Variant)
    (added_weights : PublicWeightsOnPoints42 pub.w)
    (added_shift : PublicShiftCoordinates42 pub.shift)
    (added_coefficients : PublicCoefficients42 (extraCoefficients pub.order pub.first) variant) :
    OracleEncoding42 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub where
  challenge := emittedChallenge42 pub.challenge pub.eta
  eta := emittedRep42 pub.eta
  coefficients columns := emittedCoefficients42 variant (columns 28)
  encode := encodeColumns42
  point := sampledPoint42 pub.alpha
  added_cells := encodeColumns42_cells
  added_eta := eta_encoding42 pub.eta
  added_challenge := terminalChallenge42_canonical base (canonicalEmbedding42 base) pub
  added_terminal_claims := terminalClaims42_of_shift pub added_shift
  added_coefficients columns := coefficients42_of_record (extraCoefficients pub.order pub.first) variant added_coefficients (columns 28)
  added_coordinates round _ a _ x i := sampledPoint42_coordinates pub.alpha round a x i
  added_weights round _ a _ x := maskWeights42_on_points pub.w added_weights (sampledPoint42 pub.alpha round a x)
    (by unfold sampledPoint42; exact List.length_ofFn)
    (oracleCoord41 pub.alpha round a) x (sampledPoint42_coordinates pub.alpha round a x)
  added_claims columns round _ a _ x := maskClaims42_canonical columns (sampledPoint42 pub.alpha round a x)
    (oracleCoord41 pub.alpha round a) x (sampledPoint42_coordinates pub.alpha round a x)
  added_suffix := suffix_enumeration42 platform pub.alpha

#print axioms canonicalOracleEncoding42
end I3
