import OracleMatch41c
import OracleTerminal41
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)

/-- Component assembly at one point. The extra match and all encoding
hypotheses are ADDED; no round or suffix enumeration is asserted. -/
theorem oracle_components41 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (challenge : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Columns QM31Exact 10 → Array aspis_core.field.QM31 1024#usize)
    (encode : Columns QM31Exact 10 → QColumns)
    (columns : Columns QM31Exact 10) (point : List QM31Exact)
    (coord : Nat → Polynomial QM31Exact) (z : QM31Exact)
    (added_weights : MaskWeights41 pub.w point coord z)
    (added_claims : MaskClaims41 columns (encode columns) point coord z)
    (added_coordinates : ∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0)
    (added_eta : pub.eta = absQM31 eta)
    (added_terminal : TerminalMatch41 base tr sp pub challenge encode)
    (added_extra : extraL (extraCoefficients pub.order pub.first) (point.getD 8 0) (point.getD 9 0)
      (columns 28) = (actualExtraPolynomial (coefficients columns) coord).eval z) :
    oracle pub.w (extraCoefficients pub.order pub.first) pub.shift (terminal40 tr sp)
      pub.challenge pub.eta columns point =
      (actualMaskPolynomial (encode columns) coord + C (absQM31 eta) *
        actualTerminalPolynomial sp (encode columns) challenge coord +
        actualExtraPolynomial (coefficients columns) coord).eval z := by
  have hm := mask_match41 pub.w columns (encode columns) point coord z added_weights added_claims
  have ht := added_terminal columns point coord z added_coordinates
  unfold oracle
  rw [hm, ht, added_extra, added_eta]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

#print axioms oracle_components41
end I3
