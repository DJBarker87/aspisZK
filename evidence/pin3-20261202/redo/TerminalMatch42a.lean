import TerminalEval42a
import OracleMatch42a
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] completeTerminalPolynomial actualTerminalPolynomial

theorem claims40_trace42 {F : Type} [Field F] {base : Subfield F} {embedding : Embedding39 F base}
    (tr : TerminalTransport40 F base embedding) (q : Fin 3 → Fin 17 → F)
    (w l : Nat) (hw : w < 3) (hl : l < 16) :
    claims40 tr q (w*28+l) = C (tr.exact (q ⟨w,hw⟩ ⟨l,by omega⟩)) := by
  have hd : (w*28+l)/28=w := by omega
  have hm : (w*28+l)%28=l := by omega
  simp only [claims40, hd, hm, dif_pos hw, dif_pos hl]

theorem claims40_helper42 {F : Type} [Field F] {base : Subfield F} {embedding : Embedding39 F base}
    (tr : TerminalTransport40 F base embedding) (q : Fin 3 → Fin 17 → F) :
    claims40 tr q 26 = C (tr.exact (q 0 16)) := by
  simp [claims40]

/-- ADDED argument encoding, below the terminal computation. The public
record determines the three claim points; the encoder determines their MLEs. -/
def TerminalClaims42 {E : Type} [Field E]
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (encode : Columns QM31Exact 10 → QColumns) : Prop :=
  ∀ (columns : Columns QM31Exact 10) (point : List QM31Exact)
      (coord : Nat → Polynomial QM31Exact) (z : QM31Exact),
    (∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) →
    (∀ w : Fin 3, ∀ l : Fin 16,
      mle (columns ⟨l.val,by omega⟩) (claimPoints pub.shift point w) =
      (actualSelectedPolynomial (encode columns) (fun i => coord i.val) (w.val*28+l.val)).eval z) ∧
    mle (columns 26) point = (actualSelectedPolynomial (encode columns) (fun i => coord i.val) 26).eval z

/-- ADDED agreement with the emitted semantic challenge; lambda is compared
at the representative used by the emitted pattern table. -/
structure TerminalChallenge42 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (c : aspis_core.state_only_prefix.r0.Challenges) : Prop where
  added_exact_identity : tr.exact = RingEquiv.refl QM31Exact
  added_lambda : tr.lambdaRep pub.challenge.lambda = c.lambda
  added_chi : pub.challenge.chi = absQM31 c.chi
  added_theta : pub.challenge.theta = absQM31 c.theta
  added_mu : pub.challenge.mu = absQM31 c.mu
  added_zc : pub.challenge.zc = fun i => absQM31 c.zc[i.val]!

#check TerminalClaims42
#check TerminalChallenge42
#print axioms claims40_trace42
#print axioms claims40_helper42
end I3
