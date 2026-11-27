import ValidJoin45a
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local instance] AspisV8R15.ExactTowerBase.m31PrimeFact AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local irreducible] encodeColumns42 encodedLane42 lanePolynomial mle

/-- ADDED record fact: only length-ten input points are constrained. This
is the body of DomainRecordShift42.PublicShiftCoordinates42' at the linking
lane, lean/DomainRecordShift42.lean (source lines recorded in the report). -/
def PublicShiftOn10_45 (shift : Fin 2 → List QM31Exact → List QM31Exact) : Prop :=
  ∀ point, point.length = 10 → ∀ w (i : Fin 10),
    (claimPoints shift point w).getD i.val 0 = (shiftedPoint42 point w).getD i.val 0

def TerminalClaimsOn10_45 {E : Type} [Field E]
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (encode : Columns QM31Exact 10 → QColumns) : Prop :=
  ∀ (columns : Columns QM31Exact 10) (point : List QM31Exact) (hlen : point.length = 10)
      (coord : Nat → Polynomial QM31Exact) (z : QM31Exact),
    (∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) →
    (∀ w : Fin 3, ∀ l : Fin 16,
      mle (columns ⟨l.val,by omega⟩) (claimPoints pub.shift point w) =
      (actualSelectedPolynomial (encode columns) (fun i => coord i.val) (w.val*28+l.val)).eval z) ∧
    mle (columns 26) point = (actualSelectedPolynomial (encode columns) (fun i => coord i.val) 26).eval z

def TerminalMatchOn10_45 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (challenge : aspis_core.state_only_prefix.r0.Challenges)
    (encode : Columns QM31Exact 10 → QColumns) : Prop :=
  ∀ (columns : Columns QM31Exact 10) (point : List QM31Exact) (hlen : point.length = 10)
      (coord : Nat → Polynomial QM31Exact) (z : QM31Exact),
    (∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) →
    terminal40 tr sp
      ((traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift point columns)).1)
      point pub.challenge = (actualTerminalPolynomial sp (encode columns) challenge coord).eval z

theorem selected_claim_encoding45 (shift : Fin 2 → List QM31Exact → List QM31Exact)
    (added_shift : PublicShiftOn10_45 shift) (columns : Columns QM31Exact 10)
    (point : List QM31Exact) (hlen : point.length = 10) (coord : Nat → Polynomial QM31Exact) (z : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) (w : Fin 3) (l : Fin 28) :
    (actualSelectedPolynomial (encodeColumns42 columns) (fun i : Fin 10 => coord i.val) (w.val*28+l.val)).eval z =
      mle (columns ⟨l.val,by omega⟩) (claimPoints shift point w) := by
  unfold actualSelectedPolynomial
  rw [flattenPolynomial_cell _ w.val l.val w.isLt l.isLt]
  have hl : l.val < 29 := by omega
  simp only [claimAtPolynomial, dif_pos w.isLt, dif_pos hl]
  exact lane_encoding42 columns (statementPolynomial (fun i : Fin 10 => coord i.val) w)
    (claimPoints shift point w) z ((fun i => (statement_coordinates42 coord point z hc w i).trans (added_shift point hlen w i).symm)) ⟨l.val,hl⟩

theorem terminalClaims45_of_shift {E : Type} [Field E]
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (added_shift : PublicShiftOn10_45 pub.shift) : TerminalClaimsOn10_45 pub encodeColumns42 := by
  intro columns point hlen coord z hc
  constructor
  · intro w l
    exact (selected_claim_encoding45 pub.shift added_shift columns point hlen coord z hc w ⟨l.val,by omega⟩).symm
  · have he := (selected_claim_encoding45 pub.shift added_shift columns point hlen coord z hc 0 ⟨26,by decide⟩).symm
    have h0 : (0 : Fin 3).val = 0 := rfl
    have h26 : (⟨26,by decide⟩ : Fin 29) = 26 := rfl
    simpa only [claimPoints,Fin.cases_zero,h0,Fin.val_mk,Nat.zero_mul,Nat.zero_add,h26] using he

#print axioms selected_claim_encoding45
#print axioms terminalClaims45_of_shift
end I3
