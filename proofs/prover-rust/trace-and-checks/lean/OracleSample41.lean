import OracleSampleMacro41
import OracleMacroComponents41
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.TypedSpecPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

theorem sample_oracle_match41 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (added_encoding : OracleEncoding41 base tr sp pub)
    (columns : Columns QM31Exact 10) (round : U32) (hr : round.val < 10)
    (assignment : Nat) (ha : assignment < oracleCount41 round) (x : QM31Exact) :
    (sampleOracleTerm(sp,added_encoding.encode columns,added_encoding.challenge,added_encoding.eta,
      added_encoding.coefficients columns,oracleBase41 pub.alpha,round,U32.wrapping_sub 9#u32 round,assignment)).eval x =
    oracle pub.w (extraCoefficients pub.order pub.first) pub.shift (terminal40 tr sp)
      pub.challenge pub.eta columns (added_encoding.point round assignment x) := by
  have hcoords := added_encoding.added_coordinates round hr assignment ha x
  have hextra := extra_match41 (extraCoefficients pub.order pub.first)
    (columns 28) (added_encoding.coefficients columns)
    (added_encoding.point round assignment x) (oracleCoord41 pub.alpha round assignment) x
    (added_encoding.added_coefficients columns) (hcoords ⟨8, by omega⟩) (hcoords ⟨9, by omega⟩)
  have h := oracle_macro_components41 base tr sp pub added_encoding.challenge added_encoding.eta
    added_encoding.coefficients added_encoding.encode columns
    (added_encoding.point round assignment x) (oracleCoord41 pub.alpha round assignment) x
    (added_encoding.added_weights round hr assignment ha x)
    (added_encoding.added_claims columns round hr assignment ha x) hcoords
    added_encoding.added_eta added_encoding.added_terminal hextra
  exact (congrArg (fun p : Polynomial QM31Exact => p.eval x)
    (sample_macro_shape41 sp (added_encoding.encode columns) added_encoding.challenge added_encoding.eta
      (added_encoding.coefficients columns) pub.alpha round assignment)).trans h.symm

#print axioms sample_oracle_match41
end I3
