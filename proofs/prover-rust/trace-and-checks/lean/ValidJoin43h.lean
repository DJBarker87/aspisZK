import ValidJoin43g
noncomputable section
namespace I3
open Classical
open PTOP.EarlyRows PTOP.LinkModel PTOP.ComposeArithmetic23P
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def modelRow43 {F : Type} [Field F] (pre : Columns F 10) (index : ℕ)
    (variant : R0P.Variant) (lambda : F) (r : TraceRows) : R0P.CopyRowExtension F :=
  PTOP.TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val, by omega⟩ r)
    (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) lambda index variant

/- `model_clear_row43` (the pole-clearness of an active row) is RETIRED in the HVZK pin: the emitted
helper is total and the copy residual muted, so no clearness fact is needed or true at poles. -/

end I3
