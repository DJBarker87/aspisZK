import OracleRoundEncoding41
import TerminalMatch42b
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)

structure OracleEncoding42 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22) where
  challenge : aspis_core.state_only_prefix.r0.Challenges
  eta : aspis_core.field.QM31
  coefficients : Columns QM31Exact 10 → Array aspis_core.field.QM31 1024#usize
  encode : Columns QM31Exact 10 → QColumns
  point : U32 → Nat → QM31Exact → List QM31Exact
  added_cells : ∀ C l r, colCell23 (encode C) l.val (rowIndex39 r) = C l r
  added_eta : pub.eta = absQM31 eta
  added_challenge : TerminalChallenge42 base tr pub challenge
  added_terminal_claims : TerminalClaims42 pub encode
  added_coefficients : ∀ C, ExtraCoefficients41 (extraCoefficients pub.order pub.first) (C 28) (coefficients C)
  added_coordinates : ∀ round, round.val < 10 → ∀ a, a < oracleCount41 round → ∀ x (i : Fin 10),
    (oracleCoord41 pub.alpha round a i.val).eval x = (point round a x).getD i.val 0
  added_weights : ∀ round, round.val < 10 → ∀ a, a < oracleCount41 round → ∀ x,
    MaskWeights41 pub.w (point round a x) (oracleCoord41 pub.alpha round a) x
  added_claims : ∀ C round, round.val < 10 → ∀ a, a < oracleCount41 round → ∀ x,
    MaskClaims41 C (encode C) (point round a x) (oracleCoord41 pub.alpha round a) x
  added_suffix : ∀ round (hr : round.val < 10) x,
    SuffixEnumeration41 (oracleCount41 round) (9-round.val)
      (fun a => point round a x) (oraclePrefix41 pub.alpha round hr) x


/-- TerminalMatch41 is derived here; every other encoding field remains ADDED. -/
def OracleEncoding42.to41 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (e : OracleEncoding42 base tr sp pub) : OracleEncoding41 base tr sp pub where
  challenge := e.challenge
  eta := e.eta
  coefficients := e.coefficients
  encode := e.encode
  point := e.point
  added_cells := e.added_cells
  added_eta := e.added_eta
  added_terminal := terminal_match42 base tr sp pub e.challenge e.encode e.added_challenge e.added_terminal_claims
  added_coefficients := e.added_coefficients
  added_coordinates := e.added_coordinates
  added_weights := e.added_weights
  added_claims := e.added_claims
  added_suffix := e.added_suffix

#print axioms OracleEncoding42.to41
end I3
