import ValidJoin45c
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] completeTerminalPolynomial actualTerminalPolynomial actualSelectedPolynomial claimAtPolynomial lanePolynomial mlePolynomial mle

theorem terminal_match_on10_45 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (c : aspis_core.state_only_prefix.r0.Challenges) (encode : Columns QM31Exact 10 → QColumns)
    (added_challenge : TerminalChallenge42 base tr pub c)
    (added_claims : TerminalClaimsOn10_45 pub encode) : TerminalMatchOn10_45 base tr sp pub c encode := by
  intro columns point hlen coord z hc
  obtain ⟨ht,hh⟩ := added_claims columns point hlen coord z hc
  let q := (traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift point columns)).1
  let p := actualSelectedPolynomial (encode columns) (fun i => coord i.val)
  have hp : ∀ w, w < 3 → ∀ l, l < 16 →
      claims40 tr q (w*28+l) = C ((p (w*28+l)).eval z) := by
    intro w hw l hl
    rw [claims40_trace42 tr q w l hw hl, added_challenge.added_exact_identity]
    simp only [RingEquiv.refl_apply]
    have hq : q ⟨w,hw⟩ ⟨l,by omega⟩ = mle (columns ⟨l,by omega⟩) (claimPoints pub.shift point ⟨w,hw⟩) := by
      simp only [q, traceClaims, row25, uLane, dif_pos hl]
    exact congrArg C (hq.trans (ht ⟨w,hw⟩ ⟨l,hl⟩))
  have hhelper : claims40 tr q 26 = C ((p 26).eval z) := by
    rw [claims40_helper42, added_challenge.added_exact_identity]
    simp only [RingEquiv.refl_apply]
    have hq : q 0 16 = mle (columns 26) point := by
      simp [q, traceClaims, row25, uLane, claimPoints]
    exact congrArg C (hq.trans hh)
  have he := completeTerminal_congr42 sp c.lambda (absQM31 c.chi) (absQM31 c.theta) (absQM31 c.mu)
    (fun i => absQM31 c.zc[i.val]!) (claims40 tr q) (fun i => C ((p i).eval z))
    (fun i => C (point.getD i 0)) (fun i => C ((coord i).eval z)) hp hhelper
    (fun i => congrArg C (hc i).symm)
  change terminal40 tr sp q point pub.challenge = _
  unfold terminal40
  rw [added_challenge.added_exact_identity]
  simp only [RingEquiv.refl_apply, RingEquiv.symm_refl]
  rw [added_challenge.added_lambda, added_challenge.added_chi, added_challenge.added_theta,
    added_challenge.added_mu, added_challenge.added_zc]
  rw [he]
  unfold actualTerminalPolynomial
  exact (completeTerminalPolynomial_eval42 sp c.lambda (absQM31 c.chi) (absQM31 c.theta)
    (absQM31 c.mu) (fun i => absQM31 c.zc[i.val]!) p coord z).symm

#print axioms terminal_match_on10_45
end I3
