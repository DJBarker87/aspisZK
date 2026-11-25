import ValidJoin43d1
import ComposeArithmetic23P
noncomputable section
namespace I3
open Classical
open PTOP.EarlyRows PTOP.LinkModel PTOP.ComposeArithmetic23P
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- The actual helperR at an active row is its accumulated helperRowR. -/
theorem model_helper_active43 {F : Type} [Field F]
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (lambda chi : F) (r : TraceRows) (hr : R0P.CopyActiveRow (R0P.rowOf r)) :
    PTOP.TraceValidityP.helperR pre index variant lambda chi r =
      PTOP.TraceValidityP.helperRowR
        (PTOP.TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val, by omega⟩ r)
          (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) lambda index variant) chi := by
  unfold PTOP.TraceValidityP.helperR
  exact if_pos hr

#print axioms model_helper_active43
end I3
