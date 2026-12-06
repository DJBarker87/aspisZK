import BankRead
import ColumnsTransport
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder

/-- Instantiate pt, actual bank-loop/column returns, c,r,k,isLate,x.
This is the common transport interface for every registry family. -/
theorem physical_cell_transport : PhysicalCellTransport := by
  intro platform pt stable late bank c r k isLate x hc hr hk hm hb hx hcol
  have hread := merged_loop_read pt _ _ stable late k isLate x (by omega) hb hx hm
  have hcolumns := columns_read _ bank hcol c.val hc r.val hr
  rw [← hk] at hcolumns
  exact hcolumns.trans hread

#print axioms physical_cell_transport
end I2
