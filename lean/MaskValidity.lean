import SpecAttempt

/-! Stop-condition record: balancing can write a trace cell read by a terminal.

`LateRows.sourceColumns` balances every lane before the a/b projections. A raw
source vanishing at Boolean zero need not vanish there after this operation.
The terminal below reads exactly that cell through row25 and traceClaims.
This one-dimensional diagnostic does not instantiate Public (its order requires
2^n = 16*m), and is not the requested boundaryValid violator or positive toy.
No MaskNoninterference structure or all-mask reduction is asserted here: the
brief requires reporting this specification finding without working around it.

ConcreteSources.bSource currently has one eligibility set for all sixteen
trace lanes. The required support test is per lane and through Public.shift:
every cell contributing to a selected claim at x or either shifted point must
be unchanged after balancing, including the dependent Boolean-zero cell.
Raw eligibility disjointness alone does not establish that test.
-/
noncomputable section
open scoped BigOperators
namespace PTOP.MaskValidity
open EarlyRows LateRows
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev Row := Fin 1 → Bool

/-- A raw mask in lane zero at the other Boolean row. -/
def diagnosticSource : ℚ →+ Columns ℚ 1 where
  toFun b l row := if l = 0 ∧ row 0 = true then b else 0
  map_zero' := by ext l row; simp
  map_add' b d := by ext l row; dsimp; split_ifs <;> simp

def diagnosticColumns (b : ℚ) : Columns ℚ 1 :=
  sourceColumns {fun _ => true} (0 : ℚ →+ Columns ℚ 1)
    diagnosticSource 0 0 b

def readingTerminal (s : Fin 3 → Fin 17 → ℚ) (_ : List ℚ) (_ : Unit) : ℚ :=
  s 0 0

theorem raw_zero (b : ℚ) : diagnosticSource b 0 (fun _ => false) = 0 := by
  simp [diagnosticSource]

theorem balanced_zero (b : ℚ) : diagnosticColumns b 0 (fun _ => false) = -b := by
  simp [diagnosticColumns, sourceColumns, balanceColumns, balanced,
    aColumns, bColumns, aLane, diagnosticSource]

theorem mle_one_zero (C : Column ℚ 1) : mle C [0] = C (fun _ => false) := by
  classical
  unfold mle
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [Fin.prod_univ_succ]
  · intro row _ hrow
    have ht : row 0 = true := by
      cases h : row 0 with
      | false =>
        exfalso
        apply hrow
        funext i
        fin_cases i
        exact h
      | true => rfl
    simp [Fin.prod_univ_succ, ht]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The actual terminal argument exposes the newly written cell. -/
theorem terminal_reads_balanced_zero
    (dc : Column ℚ 1 →ₗ[ℚ] ProtocolRecords.Vec ℚ 56)
    (shift : Fin 2 → List ℚ → List ℚ) (b : ℚ) :
    readingTerminal ((traceClaims (row25 dc shift [0] (diagnosticColumns b))).1)
      [0] () = -b := by
  change mle (diagnosticColumns b (uLane 0)) [0] = -b
  rw [mle_one_zero]
  exact balanced_zero b

theorem balancing_changes_read_cell :
    diagnosticSource 1 0 (fun _ => false) ≠ diagnosticColumns 1 0 (fun _ => false) := by
  rw [raw_zero, balanced_zero]
  norm_num

#print axioms raw_zero
#print axioms balanced_zero
#print axioms mle_one_zero
#print axioms terminal_reads_balanced_zero
#print axioms balancing_changes_read_cell
end PTOP.MaskValidity
