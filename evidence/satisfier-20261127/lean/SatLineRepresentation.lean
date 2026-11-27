import OracleComponents41
import OracleMatch41d

noncomputable section
namespace PTOP.Satisfier
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- Changing the distinguished coordinate of a list is a symbolic line.
There is no machine-word enumeration or concrete suffix reduction here. -/
theorem selector_list_coordinates (pre suffix : List QM31Exact) (x : QM31Exact) (i : Nat) :
    (I3.selectorLine (fun k => (pre ++ 0 :: suffix).getD k 0) pre.length i).eval x =
      (pre ++ x :: suffix).getD i 0 := by
  induction pre generalizing i with
  | nil =>
    cases i <;> simp [I3.selectorLine]
  | cons a pre ih =>
    cases i with
    | zero => simp [I3.selectorLine]
    | succ i => simpa [I3.selectorLine] using ih i

/-- Keep the Fin projection identical to the native degree lemma's index.
The equality is transported while both indices are still symbolic. -/
theorem selector_list_coordinates_at (pre suffix : List QM31Exact) (x : QM31Exact)
    (r : Fin 10) (hr : r.val = pre.length) (i : Nat) :
    (I3.selectorLine (fun k => (pre ++ 0 :: suffix).getD k 0) r.val i).eval x =
      (pre ++ x :: suffix).getD i 0 := by
  rw [hr]
  exact selector_list_coordinates pre suffix x i

/-- Pointwise representation facts only. Suffix enumeration and platform
constants are absent; encoders remain abstract throughout the generic proof. -/
structure LineRepresentation {L : Type} [Field L] (base : Subfield QM31Exact)
    {embedding : I3.Embedding39 QM31Exact base}
    (tr : I3.TerminalTransport40 QM31Exact base embedding) (sp : I3.DigestPublic)
    (pub : PTOP.SpecAttempt.Public QM31Exact L (SemanticChallenges22 QM31Exact) 10 64 22) where
  challenge : aspis_core.state_only_prefix.r0.Challenges
  eta : aspis_core.field.QM31
  coefficients : Columns QM31Exact 10 → Array aspis_core.field.QM31 1024#usize
  encode : Columns QM31Exact 10 → I3.QColumns
  etaLaw : pub.eta = PVQM31.absQM31 eta
  terminalLaw : I3.TerminalMatch41 base tr sp pub challenge encode
  coefficientLaw : ∀ columns, I3.ExtraCoefficients41 (extraCoefficients pub.order pub.first)
    (columns 28) (coefficients columns)
  weightLaw : ∀ (point : List QM31Exact), point.length = 10 →
    ∀ (coord : Nat → Polynomial QM31Exact) (x : QM31Exact),
    (∀ i : Fin 10, (coord i.val).eval x = point.getD i.val 0) →
    I3.MaskWeights41 pub.w point coord x
  claimLaw : ∀ (columns : Columns QM31Exact 10) (point : List QM31Exact)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact),
    (∀ i : Fin 10, (coord i.val).eval x = point.getD i.val 0) →
    I3.MaskClaims41 columns (encode columns) point coord x


#print axioms selector_list_coordinates
end PTOP.Satisfier
end
