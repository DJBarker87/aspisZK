#!/usr/bin/env python3
"""Emit lean/SatCloseTree.lean: sixteen column = row-tree comparisons and the
cell_tree transport. Run from the evidence lean directory."""
cols=''.join('''theorem column_tree_%d : PTOP.Satisfier.Payment.columns.getD %d [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD %d 0) := by
  decide +kernel

''' % (i,i,i) for i in range(16))
cases='\n'.join('  | %d, _ => rw [column_tree_%d]; exact ofFn_getD _ r hr' % (i,i) for i in range(16))+'\n  | n+16, h => absurd h (by omega)'
src='''import SatPaymentData
import SatTreeData

/-! The balanced row tree of SatTreeData equals the exported column lists, column
by column (one bounded kernel comparison of 1024 cells each). A cell read then
costs ten branches instead of a walk along a 1024-element list. -/
namespace PTOP.Satisfier.Close
open PTOP.Satisfier
set_option autoImplicit false
set_option maxRecDepth 8192

/-- Ten-branch cell read from the row tree. -/
def treeCell (i r : Nat) : Nat :=
  if h : r < 1024 then (RowTree.lookup TreePayment.rows ⟨r, h⟩).getD i 0 else 0

theorem ofFn_getD (f : Fin 1024 → Nat) (r : Nat) (hr : r < 1024) :
    (List.ofFn f).getD r 0 = f ⟨r, hr⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hr]

'''+cols+'''theorem cell_tree (i r : Nat) (hi : i < 16) (hr : r < 1024) :
    (PTOP.Satisfier.Payment.columns.getD i []).getD r 0 = treeCell i r := by
  unfold treeCell
  rw [dif_pos hr]
  match i, hi with
'''+cases+'''

#print axioms column_tree_0
#print axioms cell_tree
end PTOP.Satisfier.Close
'''
open('SatCloseTree.lean','w').write(src)
