import ValidJoin49p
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
attribute [local irreducible] completeCompositionPolynomial actualSelectedPolynomial colCell23 lanePolynomial mlePolynomial PTOP.EarlyRows.mle

 theorem terminal_view_match49 {E : Type} [Field E]
    (base : Subfield QM31Exact) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (matchTerminal : TerminalMatchOn10_45 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub c encodeColumns42)
    (columns : Columns QM31Exact 10) (pt : List QM31Exact) (hlen : pt.length = 10) :
    terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp
      (PTOP.MaskValidity2.view pub.shift columns pt) pt pub.challenge =
      (actualTerminalPolynomial sp (encodeColumns42 columns) c
        (fun i => Polynomial.C (pt.getD i 0))).eval 0 := by
  rw [← claims_view44 (extraCoefficients pub.order pub.first) pub.shift columns pt]
  exact matchTerminal columns pt hlen (fun i => Polynomial.C (pt.getD i 0)) 0
    (by intro i; exact Polynomial.eval_C)


#print axioms terminal_view_match49
theorem model_terminal_row49 {E : Type} [Field E]
    (base : Subfield QM31Exact) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (platform : I1.PlatformWord64) (trailing : StdU16TrailingZerosAdopted16Nov)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (matchTerminal : TerminalMatchOn10_45 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub c encodeColumns42)
    (columns : Columns QM31Exact 10)
    (compZero : CompZero31 sp c (encodeColumns42 columns)) (r : Fin 1024) :
    terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp
      (PTOP.MaskValidity2.view pub.shift columns (PTOP.MaskValidity2.point (rowBits42 r)))
      (PTOP.MaskValidity2.point (rowBits42 r)) pub.challenge =
    absQM31 c.mu * colCell23 (encodeColumns42 columns) 26 r.val +
      absQM31 c.mu * absQM31 c.mu *
        ((1 - (if (activeRowMasks[r.val / 16]!).val.testBit (r.val % 16) then 1 else 0)) *
          colCell23 (encodeColumns42 columns) 26 r.val) := by
  rw [terminal_view_match49 base sp pub c matchTerminal columns _ (by simp [PTOP.MaskValidity2.point])]
  have hp := boolean_constant_coords44 (F := QM31Exact) r
  exact terminal_row_eval31 platform trailing sp c (encodeColumns42 columns)
    (fun i => C ((PTOP.MaskValidity2.point (rowBits42 r) : List QM31Exact).getD i 0)) 0 r.val r.isLt hp
    (compZero r.val r.isLt _ 0 hp)

#print axioms model_terminal_row49
end I3
