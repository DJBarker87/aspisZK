import MleEncoding42
import ShiftEncoding42b
import OracleMatch41c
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

theorem selected_claim_encoding42 (shift : Fin 2 → List QM31Exact → List QM31Exact)
    (added_shift : PublicShiftCoordinates42 shift) (columns : Columns QM31Exact 10)
    (point : List QM31Exact) (coord : Nat → Polynomial QM31Exact) (z : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) (w : Fin 3) (l : Fin 28) :
    (actualSelectedPolynomial (encodeColumns42 columns) (fun i : Fin 10 => coord i.val) (w.val*28+l.val)).eval z =
      mle (columns ⟨l.val,by omega⟩) (claimPoints shift point w) := by
  unfold actualSelectedPolynomial
  rw [flattenPolynomial_cell _ w.val l.val w.isLt l.isLt]
  have hl : l.val < 29 := by omega
  simp only [claimAtPolynomial, dif_pos w.isLt, dif_pos hl]
  exact lane_encoding42 columns (statementPolynomial (fun i : Fin 10 => coord i.val) w)
    (claimPoints shift point w) z (statement_coordinates42_of_record shift added_shift coord point z hc w) ⟨l.val,hl⟩

theorem terminalClaims42_of_shift {E : Type} [Field E]
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (added_shift : PublicShiftCoordinates42 pub.shift) : TerminalClaims42 pub encodeColumns42 := by
  intro columns point coord z hc
  constructor
  · intro w l
    exact (selected_claim_encoding42 pub.shift added_shift columns point coord z hc w ⟨l.val,by omega⟩).symm
  · have he := (selected_claim_encoding42 pub.shift added_shift columns point coord z hc 0 ⟨26,by decide⟩).symm
    have h0 : (0 : Fin 3).val = 0 := rfl
    have h26 : (⟨26,by decide⟩ : Fin 29) = 26 := rfl
    simpa only [claimPoints,Fin.cases_zero,h0,Fin.val_mk,Nat.zero_mul,Nat.zero_add,h26] using he

theorem maskClaims42_canonical (columns : Columns QM31Exact 10) (point : List QM31Exact)
    (coord : Nat → Polynomial QM31Exact) (z : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) :
    MaskClaims41 columns (encodeColumns42 columns) point coord z := by
  intro l
  have h0 : (0:Nat)<3 := by decide
  simp only [claimAtPolynomial, dif_pos h0, dif_pos l.isLt, statementPolynomial, ite_true]
  exact (lane_encoding42 columns (fun i : Fin 10 => coord i.val) point z hc l).symm

#print axioms terminalClaims42_of_shift
#print axioms maskClaims42_canonical
end I3
