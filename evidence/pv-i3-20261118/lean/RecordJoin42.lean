import ConcreteEncoding42
import DegreeIssued42
import OracleAssembly42b
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.SpecAttemptPivot
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] Degree27

/-- Organization only: these three ADDED public-record statements remain
obligations for the linking lane, not discharged assumptions. -/
structure OraclePublicRecord42 {E : Type} [Field E]
    (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22) (variant : transport.Variant) : Prop where
  added_weights : PublicWeightsOnPoints42 g.w
  added_shift : PublicShiftCoordinates42 g.shift
  added_coefficients : PublicCoefficients42 (extraCoefficients g.order g.first) variant

theorem terminal_match42_of_record {E : Type} [Field E] (base : Subfield QM31Exact) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (added_shift : PublicShiftCoordinates42 pub.shift) :
    TerminalMatch41 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub
      (emittedChallenge42 pub.challenge pub.eta) encodeColumns42 :=
  terminal_match42 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub
    (emittedChallenge42 pub.challenge pub.eta) encodeColumns42
    (terminalChallenge42_canonical base (canonicalEmbedding42 base) pub) (terminalClaims42_of_shift pub added_shift)

def model_oracle_match42_of_record {E : Type} [Field E] (base : Subfield QM31Exact) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (platform : I1.PlatformWord64) (variant : transport.Variant)
    (added_record : OraclePublicRecord42 pub variant) :=
  ModelOracleMatch42 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub
    (canonicalOracleEncoding42 base sp pub platform variant added_record.added_weights added_record.added_shift added_record.added_coefficients)

theorem degree_join42_of_record {E : Type} [Field E] (base : Subfield QM31Exact) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (platform : I1.PlatformWord64) (variant : transport.Variant)
    (added_record : OraclePublicRecord42 pub variant) (columns : Columns QM31Exact 10) :
    Degree27 10 pub.alpha (oracle pub.w (extraCoefficients pub.order pub.first) pub.shift
      (terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp) pub.challenge pub.eta columns) :=
  degree_join42 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub
    (canonicalOracleEncoding42 base sp pub platform variant added_record.added_weights added_record.added_shift added_record.added_coefficients) columns

theorem terminalDegree42_of_record {E : Type} [Field E] (base : Subfield QM31Exact) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (platform : I1.PlatformWord64) (variant : transport.Variant)
    (added_record : OraclePublicRecord42 pub variant) :
    terminalDegree (terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp) pub := by
  intro columns
  exact degree_join42_of_record base sp pub platform variant added_record columns

theorem record_challenge42 {E : Type} [Field E]
    (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (rep : _root_.Equiv (Fin 4 → Fin 2147483647) QM31Exact) (ext : _root_.Equiv (Fin 8 → Fin 2147483647) E)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E) (c : PublicChallenges7)
    (variant : transport.Variant) (added_record : OraclePublicRecord42 g variant) :
    OraclePublicRecord42 (challengeOf22 g rep ext queryPoint foldPoint c) variant :=
  ⟨added_record.added_weights, added_record.added_shift, added_record.added_coefficients⟩

theorem degree_challenge42_of_record {E : Type} [Field E] (base : Subfield QM31Exact) (sp : DigestPublic)
    (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (rep : _root_.Equiv (Fin 4 → Fin 2147483647) QM31Exact) (ext : _root_.Equiv (Fin 8 → Fin 2147483647) E)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E) (c : PublicChallenges7)
    (platform : I1.PlatformWord64) (variant : transport.Variant) (added_record : OraclePublicRecord42 g variant) :
    terminalDegree (terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp)
      (challengeOf22 g rep ext queryPoint foldPoint c) :=
  terminalDegree42_of_record base sp _ platform variant (record_challenge42 g rep ext queryPoint foldPoint c variant added_record)

#print axioms terminal_match42_of_record
#print axioms model_oracle_match42_of_record
#print axioms degree_join42_of_record
#print axioms record_challenge42
#print axioms degree_challenge42_of_record
end I3
