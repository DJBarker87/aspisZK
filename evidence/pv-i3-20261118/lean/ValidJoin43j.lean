import ValidJoin43h
noncomputable section
namespace I3
open Classical
open PTOP.EarlyRows PTOP.LinkModel PTOP.ComposeArithmetic23P
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- Clear challenges make the active row's model copy residual vanish. -/
theorem model_helper_residual_zero43 {F : Type} [Field F]
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (lambda chi : F) (clear : helperClear23 pre index variant lambda chi)
    (r : TraceRows) (active : R0P.CopyActiveRow (R0P.rowOf r)) :
    I3Pole35.residual chi
      ((modelRow43 pre index variant lambda r).producerValues 0)
      ((modelRow43 pre index variant lambda r).producerValues 1)
      ((modelRow43 pre index variant lambda r).consumerValues 0)
      ((modelRow43 pre index variant lambda r).consumerValues 1)
      ((modelRow43 pre index variant lambda r).producerWeights 0)
      ((modelRow43 pre index variant lambda r).producerWeights 1)
      ((modelRow43 pre index variant lambda r).consumerWeights 0)
      ((modelRow43 pre index variant lambda r).consumerWeights 1)
      (PTOP.TraceValidityP.helperR pre index variant lambda chi r) = 0 := by
  have hc := model_clear_row43 pre index variant lambda chi clear r active
  have he : PTOP.TraceValidityP.helperR pre index variant lambda chi r =
      PTOP.TraceValidityP.helperRowR (modelRow43 pre index variant lambda r) chi :=
    model_helper_active43 pre index variant lambda chi r active
  rw [he]
  exact model_helper_row_residual43 (modelRow43 pre index variant lambda r) chi hc.1 hc.2

#print axioms model_helper_residual_zero43
end I3
