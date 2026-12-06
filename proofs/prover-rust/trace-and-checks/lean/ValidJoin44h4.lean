import ValidJoin44h3
import ValidJoin44f
import RecordJoin42

noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] actualTerminalPolynomial terminal40 encodeColumns42
attribute [local irreducible] completeCompositionPolynomial actualSelectedPolynomial
attribute [local irreducible] colCell23 lanePolynomial mlePolynomial PTOP.EarlyRows.mle

/-- Cube transport uses the proved TerminalMatch41; no oracle or terminal
polynomial is expanded in a rewrite or simplification. -/
theorem model_terminal_cube_zero44 {E : Type} [Field E]
    (base : Subfield QM31Exact) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (platform : I1.PlatformWord64) (trailing : StdU16TrailingZerosAdopted16Nov)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (matchTerminal : TerminalMatch41 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub c encodeColumns42)
    (columns : Columns QM31Exact 10)
    (compZero : CompZero31 sp c (encodeColumns42 columns))
    (added_helper_sums44 : LaneSums31 (encodeColumns42 columns)) :
    cube 10 (fun x => terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp
      (PTOP.MaskValidity2.view pub.shift columns x) x pub.challenge) = 0 := by
  rw [PTOP.MaskValidity2.cube_sum, ← row_sum_field42]
  have hr := model_terminal_row44 base sp pub platform trailing c matchTerminal columns compZero
  rw [Finset.sum_congr rfl (fun r _ => hr r)]
  rw [Fin.sum_univ_eq_sum_range (fun r : Nat =>
    absQM31 c.mu * colCell23 (encodeColumns42 columns) 26 r +
      absQM31 c.mu * absQM31 c.mu *
        ((1 - (if (activeRowMasks[r / 16]!).val.testBit (r % 16) then 1 else 0)) *
          colCell23 (encodeColumns42 columns) 26 r)) 1024]
  have hs := helper_terms_sum31 (absQM31 c.mu)
    (fun r => colCell23 (encodeColumns42 columns) 26 r)
    (fun r => (activeRowMasks[r / 16]!).val.testBit (r % 16) = true)
  rw [hs, added_helper_sums44.1, added_helper_sums44.2]
  simp

#print axioms model_terminal_cube_zero44
end I3
