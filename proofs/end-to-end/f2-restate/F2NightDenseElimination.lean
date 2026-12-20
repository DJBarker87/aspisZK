import F2NightDensePivot

/-! Meter the operations of the in-place dense elimination loop. Each
counter has its own unit. Array reads and writes count logical accesses. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly CompPoly.DenseMatrix

inductive EliminationOp where
  | column | searchRow | eliminationRow | zeroTest
  | product | addition | negation | inverse | read | write
deriving DecidableEq

abbrev EliminationWork := EliminationOp → Nat

def EliminationOp.search (op : EliminationOp) (rows tests : Nat) : Nat :=
  match op with
  | .column => 1
  | .searchRow => rows
  | .zeroTest | .read => tests
  | _ => 0

def EliminationOp.swap (op : EliminationOp) (cols : Nat) : Nat :=
  match op with
  | .read | .write => 2 * cols
  | _ => 0

def EliminationOp.pivot (op : EliminationOp) : Nat :=
  match op with
  | .zeroTest | .read => 1
  | _ => 0

def EliminationOp.clear (op : EliminationOp) (rows cols targets : Nat) : Nat :=
  match op with
  | .eliminationRow => rows
  | .product | .write => cols + targets * cols
  | .addition => targets * cols
  | .negation => targets
  | .inverse => 1
  | .read => cols + targets + 2 * (targets * cols)
  | _ => 0

def EliminationOp.stepCap (op : EliminationOp) (rows cols : Nat) : Nat :=
  op.search rows rows + op.swap cols + op.pivot + op.clear rows cols rows

private theorem EliminationOp.search_le (op : EliminationOp) (rows tests max : Nat)
    (hr : rows ≤ max) (ht : tests ≤ max) :
    op.search rows tests ≤ op.search max max := by
  cases op <;> first | exact hr | exact ht | exact Nat.le_refl _

private theorem EliminationOp.clear_le (op : EliminationOp) (rows cols targets : Nat)
    (h : targets ≤ rows) : op.clear rows cols targets ≤ op.clear rows cols rows := by
  have hm := Nat.mul_le_mul_right cols h
  cases op
  all_goals simp only [EliminationOp.clear]
  all_goals first
    | exact Nat.le_refl _
    | exact hm
    | exact h
    | exact Nat.add_le_add_left hm cols
    | exact Nat.add_le_add (Nat.add_le_add_left h cols) (Nat.mul_le_mul_left 2 hm)

variable {K : Type} [Field K] [BEq K]

def eliminateMetered (rows cols pivotRow pivotCol : Nat) (data : Array K) :
    Array K × EliminationWork :=
  let pivot := data.getD (pivotRow * cols + pivotCol) 0
  if pivot == 0 then
    (data, EliminationOp.pivot)
  else
    let out := Id.run do
      let mut out := scaleRowData cols pivotRow pivot⁻¹ data
      for row in [0:rows] do
        if row != pivotRow then
          let factor := -(out.getD (row * cols + pivotCol) 0)
          out := addScaledRowData cols row pivotRow factor out
      pure out
    (out, fun op => op.pivot + op.clear rows cols (rows - if pivotRow < rows then 1 else 0))

theorem eliminateMetered_spec (rows cols pivotRow pivotCol : Nat) (data : Array K) :
    let out := eliminateMetered rows cols pivotRow pivotCol data
    out.1 = normalizeAndEliminateData rows cols pivotRow pivotCol data ∧
      ∀ op, out.2 op ≤ op.pivot + op.clear rows cols rows := by
  unfold eliminateMetered normalizeAndEliminateData
  by_cases hp : (data.getD (pivotRow * cols + pivotCol) 0 == 0) = true
  · rw [if_pos hp, if_pos hp]
    exact ⟨rfl, fun _ => Nat.le_add_right _ _⟩
  · rw [ite_eq_right hp, ite_eq_right hp]
    exact ⟨rfl, fun op =>
      Nat.add_le_add_left (op.clear_le rows cols _ (Nat.sub_le _ _)) _⟩

def rrefMeteredLoop :
    Nat → Nat → Nat → Nat → Nat → Array K → Array Nat → (Array K × Array Nat) × EliminationWork
  | 0, _, _, _, _, data, pivots => ((data, pivots), fun _ => 0)
  | fuel + 1, rows, cols, col, row, data, pivots =>
    if col < cols && row < rows then
      let search := pivotTests rows cols row col data
      let searched := fun op : EliminationOp => op.search (rows - row) search.2
      match search.1 with
      | none =>
        let next := rrefMeteredLoop fuel rows cols (col + 1) row data pivots
        (next.1, searched + next.2)
      | some pivotRow =>
        let swapped := swapRowsData cols pivotRow row data
        let swap := fun op : EliminationOp => if pivotRow = row then 0 else op.swap cols
        let clear := eliminateMetered rows cols row col swapped
        let next := rrefMeteredLoop fuel rows cols (col + 1) (row + 1) clear.1 (pivots.push col)
        (next.1, fun op => searched op + swap op + clear.2 op + next.2 op)
    else
      ((data, pivots), fun _ => 0)

theorem rrefMeteredLoop_spec (fuel rows cols col row : Nat) (data : Array K) (pivots : Array Nat) :
    let out := rrefMeteredLoop fuel rows cols col row data pivots
    out.1 = rrefLoopData fuel rows cols col row data pivots ∧
      ∀ op, out.2 op ≤ fuel * op.stepCap rows cols := by
  induction fuel generalizing col row data pivots with
  | zero =>
    simp only [rrefMeteredLoop, rrefLoopData, Nat.zero_mul, Nat.le_refl, implies_true, and_self]
  | succ fuel ih =>
    simp only [rrefMeteredLoop, rrefLoopData]
    by_cases h : (col < cols && row < rows) = true
    · simp only [h, ite_true]
      obtain ⟨heq, ht⟩ := pivotTests_spec rows cols row col data
      rw [← heq]
      have hsearch (op : EliminationOp) :
          op.search (rows - row) (pivotTests rows cols row col data).2 ≤ op.search rows rows :=
        op.search_le _ _ _ (Nat.sub_le _ _) (ht.trans (Nat.sub_le _ _))
      cases hp : (pivotTests rows cols row col data).1 with
      | none =>
        obtain ⟨he, hw⟩ := ih (col + 1) row data pivots
        refine ⟨he, fun op => ?_⟩
        change op.search (rows - row) _ + _ ≤ (fuel + 1) * op.stepCap rows cols
        rw [Nat.succ_mul, Nat.add_comm (fuel * _)]
        apply Nat.add_le_add _ (hw op)
        exact (hsearch op).trans (Nat.le_add_right _ _ |>.trans
          (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)))
      | some pivotRow =>
        let swapped := swapRowsData cols pivotRow row data
        let clear := eliminateMetered rows cols row col swapped
        obtain ⟨he, hw⟩ := ih (col + 1) (row + 1) clear.1 (pivots.push col)
        obtain ⟨hc, hcw⟩ := eliminateMetered_spec rows cols row col swapped
        refine ⟨he.trans ?_, fun op => ?_⟩
        · rw [hc]
        · have hs : (if pivotRow = row then 0 else op.swap cols) ≤ op.swap cols := by
            split
            · exact Nat.zero_le _
            · exact Nat.le_refl _
          change op.search (rows - row) _ + _ + clear.2 op +
            (rrefMeteredLoop fuel rows cols (col + 1) (row + 1) clear.1 (pivots.push col)).2 op ≤
              (fuel + 1) * op.stepCap rows cols
          rw [Nat.succ_mul, Nat.add_comm (fuel * _)]
          apply Nat.add_le_add _ (hw op)
          have hh := Nat.add_le_add (Nat.add_le_add (hsearch op) hs) (hcw op)
          simpa only [EliminationOp.stepCap, Nat.add_assoc] using hh
    · rw [ite_eq_right h, ite_eq_right h]
      exact ⟨rfl, fun _ => Nat.zero_le _⟩

#print axioms eliminateMetered_spec
#print axioms rrefMeteredLoop_spec

end AspisE2E.F2Night
