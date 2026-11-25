import SpecAttemptPivot
import LateRowsPivotSpecial
import MaskValidity

/-! Pivot restatement of the one-dimensional stop-condition diagnostic of `MaskValidity`.

`MaskValidity` hard-codes the all-false row as the dependent (balanced) row of a Boolean
cube of dimension one.  Here the dependent row is an explicit parameter `pivot : Fin 1 → Bool`,
the single inactive row is the other Boolean row `flipRow pivot`, and the statements are
those of `MaskValidity`:
* the raw mask vanishes at the pivot,
* balancing writes `-b` into the pivot cell,
* a terminal reading the lane-zero claim at the pivot point sees that cell.
The old diagnostic is the instance `pivot = fun _ => false`
(`diagnosticSourceAt_false`, `diagnosticColumnsAt_false`, `raw_zero_of_pivot`,
`balanced_zero_of_pivot`).  No lemma here depends on `pivot = all-false`.
Source helper statements only. -/
noncomputable section
open scoped BigOperators
namespace PTOP.MaskValidityPivot
open EarlyRows LateRowsPivot
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev Row := Fin 1 → Bool

/-- The other Boolean row. -/
def flipRow (pivot : Row) : Row := fun i => !(pivot i)

theorem flipRow_ne (pivot : Row) : flipRow pivot ≠ pivot := by
  intro h
  have := congrFun h 0
  simp [flipRow] at this

theorem eq_pivot_or_flip (pivot r : Row) : r = pivot ∨ r = flipRow pivot := by
  have h : r 0 = pivot 0 ∨ r 0 = !(pivot 0) := by
    cases r 0 <;> cases pivot 0 <;> simp
  rcases h with h | h
  · left; funext i; fin_cases i; exact h
  · right; funext i; fin_cases i; exact h

/-- A raw mask in lane zero at the row other than the pivot. -/
def diagnosticSourceAt (pivot : Row) : ℚ →+ Columns ℚ 1 where
  toFun b l row := if l = 0 ∧ row = flipRow pivot then b else 0
  map_zero' := by ext l row; simp
  map_add' b d := by ext l row; dsimp; split_ifs <;> simp

def diagnosticColumnsAt (pivot : Row) (b : ℚ) : Columns ℚ 1 :=
  sourceColumns pivot {flipRow pivot} (0 : ℚ →+ Columns ℚ 1)
    (diagnosticSourceAt pivot) 0 0 b

theorem raw_zeroAt (pivot : Row) (b : ℚ) : diagnosticSourceAt pivot b 0 pivot = 0 := by
  simp [diagnosticSourceAt, (flipRow_ne pivot).symm]

theorem balanced_zeroAt (pivot : Row) (b : ℚ) : diagnosticColumnsAt pivot b 0 pivot = -b := by
  simp [diagnosticColumnsAt, sourceColumns, balanceColumnsAt, balancedAt,
    aColumns, bColumns, aLane, diagnosticSourceAt]

/-- The multilinear extension at a Boolean point of the one-dimensional cube reads that cell. -/
theorem mle_one_at (pivot : Row) (C : Column ℚ 1) :
    mle C [if pivot 0 then 1 else 0] = C pivot := by
  classical
  unfold mle
  rw [Finset.sum_eq_single pivot]
  · cases hp : pivot 0 <;> simp [Fin.prod_univ_succ, hp]
  · intro row _ hrow
    have hr : row 0 ≠ pivot 0 := by
      intro h; apply hrow; funext i; fin_cases i; exact h
    cases hp : pivot 0 <;> cases hr' : row 0 <;> simp_all [Fin.prod_univ_succ]
  · intro h
    exact (h (Finset.mem_univ _)).elim

def readingTerminal (s : Fin 3 → Fin 17 → ℚ) (_ : List ℚ) (_ : Unit) : ℚ :=
  s 0 0

/-- The actual terminal argument, read at the pivot point, exposes the newly written cell. -/
theorem terminal_reads_balanced_pivot (pivot : Row)
    (dc : Column ℚ 1 →ₗ[ℚ] ProtocolRecords.Vec ℚ 56)
    (shift : Fin 2 → List ℚ → List ℚ) (b : ℚ) :
    readingTerminal ((traceClaims (row25 dc shift [if pivot 0 then 1 else 0]
      (diagnosticColumnsAt pivot b))).1) [if pivot 0 then 1 else 0] () = -b := by
  change mle (diagnosticColumnsAt pivot b (uLane 0)) [if pivot 0 then 1 else 0] = -b
  rw [mle_one_at]
  exact balanced_zeroAt pivot b

theorem balancing_changes_read_cell_at (pivot : Row) :
    diagnosticSourceAt pivot 1 0 pivot ≠ diagnosticColumnsAt pivot 1 0 pivot := by
  rw [raw_zeroAt, balanced_zeroAt]
  norm_num

/-! The old diagnostic is the all-false instance. -/

theorem flipRow_false : flipRow (fun _ => false) = fun _ : Fin 1 => true := by
  funext i; simp [flipRow]

theorem diagnosticSourceAt_false :
    diagnosticSourceAt (fun _ => false) = PTOP.MaskValidity.diagnosticSource := by
  ext b l row
  simp only [diagnosticSourceAt, flipRow_false, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    PTOP.MaskValidity.diagnosticSource]
  have : (row = fun _ : Fin 1 => true) ↔ row 0 = true := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  simp only [this]

theorem diagnosticColumnsAt_false (b : ℚ) :
    diagnosticColumnsAt (fun _ => false) b = PTOP.MaskValidity.diagnosticColumns b := by
  unfold diagnosticColumnsAt PTOP.MaskValidity.diagnosticColumns
  rw [flipRow_false, diagnosticSourceAt_false, sourceColumns_false]

/-- The existing `MaskValidity.raw_zero` is the all-false instance of `raw_zeroAt`. -/
theorem raw_zero_of_pivot (b : ℚ) :
    PTOP.MaskValidity.diagnosticSource b 0 (fun _ => false) = 0 := by
  rw [← diagnosticSourceAt_false]; exact raw_zeroAt _ b

/-- The existing `MaskValidity.balanced_zero` is the all-false instance of `balanced_zeroAt`. -/
theorem balanced_zero_of_pivot (b : ℚ) :
    PTOP.MaskValidity.diagnosticColumns b 0 (fun _ => false) = -b := by
  rw [← diagnosticColumnsAt_false]; exact balanced_zeroAt _ b

#print axioms flipRow_ne
#print axioms eq_pivot_or_flip
#print axioms raw_zeroAt
#print axioms balanced_zeroAt
#print axioms mle_one_at
#print axioms terminal_reads_balanced_pivot
#print axioms balancing_changes_read_cell_at
#print axioms diagnosticSourceAt_false
#print axioms diagnosticColumnsAt_false
#print axioms raw_zero_of_pivot
#print axioms balanced_zero_of_pivot
end PTOP.MaskValidityPivot
