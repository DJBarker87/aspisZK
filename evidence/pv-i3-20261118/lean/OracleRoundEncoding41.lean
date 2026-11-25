import OracleSuffix41
import OracleMatch41d
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)

def oracleBase41 (alpha : Fin 10 → QM31Exact) (i : Nat) : QM31Exact :=
  if h : i < 10 then alpha ⟨i,h⟩ else 0

def oracleCoord41 (alpha : Fin 10 → QM31Exact) (round : U32) (assignment : Nat) :
    Nat → Polynomial QM31Exact :=
  selectorLine (suffixBase (oracleBase41 alpha) round (U32.wrapping_sub 9#u32 round)
    (I2.usizen9 assignment) (U32.wrapping_sub 9#u32 round).val) round.val

def oracleCount41 (round : U32) : Nat :=
  (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val

def oraclePrefix41 (alpha : Fin 10 → QM31Exact) (round : U32) (hr : round.val < 10) : List QM31Exact :=
  List.ofFn (fun i : Fin round.val => alpha ⟨i.val, by omega⟩)

/-- All fields below are ADDED encoding or enumeration obligations. None is an
adopted standard-library row or a claim that the concrete public satisfies it. -/
structure OracleEncoding41 {E : Type} [Field E] (base : Subfield QM31Exact)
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
  added_terminal : TerminalMatch41 base tr sp pub challenge encode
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

#check OracleEncoding41
end I3
