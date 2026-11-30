import SatPaymentData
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

theorem column_tree_0 : PTOP.Satisfier.Payment.columns.getD 0 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 0 0) := by
  decide +kernel

theorem column_tree_1 : PTOP.Satisfier.Payment.columns.getD 1 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 1 0) := by
  decide +kernel

theorem column_tree_2 : PTOP.Satisfier.Payment.columns.getD 2 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 2 0) := by
  decide +kernel

theorem column_tree_3 : PTOP.Satisfier.Payment.columns.getD 3 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 3 0) := by
  decide +kernel

theorem column_tree_4 : PTOP.Satisfier.Payment.columns.getD 4 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 4 0) := by
  decide +kernel

theorem column_tree_5 : PTOP.Satisfier.Payment.columns.getD 5 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 5 0) := by
  decide +kernel

theorem column_tree_6 : PTOP.Satisfier.Payment.columns.getD 6 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 6 0) := by
  decide +kernel

theorem column_tree_7 : PTOP.Satisfier.Payment.columns.getD 7 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 7 0) := by
  decide +kernel

theorem column_tree_8 : PTOP.Satisfier.Payment.columns.getD 8 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 8 0) := by
  decide +kernel

theorem column_tree_9 : PTOP.Satisfier.Payment.columns.getD 9 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 9 0) := by
  decide +kernel

theorem column_tree_10 : PTOP.Satisfier.Payment.columns.getD 10 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 10 0) := by
  decide +kernel

theorem column_tree_11 : PTOP.Satisfier.Payment.columns.getD 11 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 11 0) := by
  decide +kernel

theorem column_tree_12 : PTOP.Satisfier.Payment.columns.getD 12 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 12 0) := by
  decide +kernel

theorem column_tree_13 : PTOP.Satisfier.Payment.columns.getD 13 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 13 0) := by
  decide +kernel

theorem column_tree_14 : PTOP.Satisfier.Payment.columns.getD 14 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 14 0) := by
  decide +kernel

theorem column_tree_15 : PTOP.Satisfier.Payment.columns.getD 15 [] =
    List.ofFn (fun r : Fin 1024 => (RowTree.lookup TreePayment.rows r).getD 15 0) := by
  decide +kernel

theorem cell_tree (i r : Nat) (hi : i < 16) (hr : r < 1024) :
    (PTOP.Satisfier.Payment.columns.getD i []).getD r 0 = treeCell i r := by
  unfold treeCell
  rw [dif_pos hr]
  match i, hi with
  | 0, _ => rw [column_tree_0]; exact ofFn_getD _ r hr
  | 1, _ => rw [column_tree_1]; exact ofFn_getD _ r hr
  | 2, _ => rw [column_tree_2]; exact ofFn_getD _ r hr
  | 3, _ => rw [column_tree_3]; exact ofFn_getD _ r hr
  | 4, _ => rw [column_tree_4]; exact ofFn_getD _ r hr
  | 5, _ => rw [column_tree_5]; exact ofFn_getD _ r hr
  | 6, _ => rw [column_tree_6]; exact ofFn_getD _ r hr
  | 7, _ => rw [column_tree_7]; exact ofFn_getD _ r hr
  | 8, _ => rw [column_tree_8]; exact ofFn_getD _ r hr
  | 9, _ => rw [column_tree_9]; exact ofFn_getD _ r hr
  | 10, _ => rw [column_tree_10]; exact ofFn_getD _ r hr
  | 11, _ => rw [column_tree_11]; exact ofFn_getD _ r hr
  | 12, _ => rw [column_tree_12]; exact ofFn_getD _ r hr
  | 13, _ => rw [column_tree_13]; exact ofFn_getD _ r hr
  | 14, _ => rw [column_tree_14]; exact ofFn_getD _ r hr
  | 15, _ => rw [column_tree_15]; exact ofFn_getD _ r hr
  | n+16, h => absurd h (by omega)

#print axioms column_tree_0
#print axioms cell_tree
end PTOP.Satisfier.Close
