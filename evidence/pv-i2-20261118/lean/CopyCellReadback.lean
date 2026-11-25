import BankFrame
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Physical path cells read their exact row-major Parts.path address. -/
theorem copy_cell_path_read pt c r x
    (hc : c < C1_COLS) (hp : ¬r < PATH_ROW0) (ha : r < AUX_ROW0)
    (h : copy_cell pt c r = ok x) :
    x = pt.path[(((r.wrapping_sub PATH_ROW0).wrapping_mul 16#usize).wrapping_add c).val]! := by
  unfold copy_cell at h
  simp only [hc, hp, ha, ↓reduceIte, lift, bind_ok] at h
  exact index_read _ _ _ h

/-- The same address transport for auxiliary cells; independent of link family. -/
theorem copy_cell_aux_read pt c r x
    (hc : c < C1_COLS) (hp : ¬r < PATH_ROW0) (ha : ¬r < AUX_ROW0)
    (h : copy_cell pt c r = ok x) :
    x = pt.aux[(((r.wrapping_sub AUX_ROW0).wrapping_mul 16#usize).wrapping_add c).val]! := by
  unfold copy_cell at h
  simp only [hc, hp, ha, ↓reduceIte, lift, bind_ok] at h
  exact index_read _ _ _ h

#print axioms copy_cell_path_read
#print axioms copy_cell_aux_read
end I2
