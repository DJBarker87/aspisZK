import ShiftEncoding42a
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- The earlier full-list predicate is too strong on malformed list lengths:
point=[] and w=0 have lengths zero and ten. It is never assumed downstream. -/
theorem publicShift42_length_counterexample (shift : Fin 2 → List QM31Exact → List QM31Exact) :
    ¬ PublicShift42 shift := by
  intro h
  have hh := congrArg List.length (h [] 0)
  simp only [claimPoints, Fin.cases_zero, List.length_nil, shiftedPoint42, List.length_ofFn] at hh
  omega

/-- ADDED public-record statement, only on the ten coordinates actually read.
On non-length-ten lists this explicitly fixes the zero-padding convention;
it is stronger than a record description restricted to canonical arrays. -/
def PublicShiftCoordinates42 (shift : Fin 2 → List QM31Exact → List QM31Exact) : Prop :=
  ∀ point w (i : Fin 10), (claimPoints shift point w).getD i.val 0 = (shiftedPoint42 point w).getD i.val 0

theorem statement_coordinates42_of_record (shift : Fin 2 → List QM31Exact → List QM31Exact)
    (added_shift : PublicShiftCoordinates42 shift) (coord : Nat → Polynomial QM31Exact)
    (point : List QM31Exact) (z : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) (w : Fin 3) (i : Fin 10) :
    (statementPolynomial (fun i : Fin 10 => coord i.val) w i).eval z = (claimPoints shift point w).getD i.val 0 :=
  (statement_coordinates42 coord point z hc w i).trans (added_shift point w i).symm

#print axioms publicShift42_length_counterexample
#print axioms statement_coordinates42_of_record
end I3
