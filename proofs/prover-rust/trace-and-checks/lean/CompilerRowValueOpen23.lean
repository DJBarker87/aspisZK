import CompilerRowValueRangeTerminal22
import CompilerRowValueRangeEval22
import CompilerRowLaneRow23
import I3FlattenPolynomial
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The value auxiliary cells that the emitted value lanes read: rows 1008..1013, 1016, 1020, 1022 in
columns 0..10 (three bases `2j`, their successors and their xor-12 partners), row 1014 in columns 0..2
and row 1015 in columns 0..1. These are exactly the cells `value_aux_cell_is_used` declares as
relation-used (translated by the forest offset 48); every other cell of the block is mask-eligible. -/
def UsedValueCell23 (i r : Nat) : Prop :=
  (i ≤ 10 ∧ ((1008 ≤ r ∧ r ≤ 1013) ∨ r=1016 ∨ r=1020 ∨ r=1022)) ∨ (r=1014 ∧ i<3) ∨ (r=1015 ∧ i<2)

/-- Per-execution antecedent: the oracle's columns equal the lifted compiler bank cells at the used
value cells. Derived from the masking frame by `columns_agree23`. -/
def ColumnsAgree23 (columns : QColumns) (c : I1.Compilation) : Prop :=
  ∀ i r, UsedValueCell23 i r →
    colCell23 columns i r=baseToQ (absM31 (I2.bankWord9 c i r))

theorem claimAt_eval23 (columns : QColumns) (point : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat)
    (hr0 : r0<1024)
    (hp : ∀ i, i<10 → (point i).eval x=if (r0/2^(9-i))%2=0 then 0 else 1)
    (w l : Nat) (hw : w<3) (hl : l<29) :
    (claimAtPolynomial columns (fun k : Fin 10 => point k.val) w l).eval x =
      colCell23 columns l (statementRow23 ⟨w,hw⟩ r0) := by
  unfold claimAtPolynomial
  rw [dif_pos hw,dif_pos hl]
  exact lane_row_eval23 columns _ x r0 hr0 (fun i => hp i.val i.isLt) ⟨w,hw⟩ ⟨l,hl⟩

#print axioms claimAt_eval23
end I3
