import ValidJoin46c
noncomputable section
namespace I3
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- The two sparse links select different reciprocal terms as the free
append index changes. No trace data or large fold is evaluated. -/
theorem row539_helper_values46 {F : Type} [Field F] (o : Fin 16 → F) (lambda chi : F) :
    PTOP.TraceValidityP.helperRowR
      (PTOP.TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel 539))
        lambda 0 .privateTransfer) chi =
      (chi - ((1124073496 : F) + R0P.copyPatternValuesLiteral o lambda 1))⁻¹ ∧
    PTOP.TraceValidityP.helperRowR
      (PTOP.TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel 539))
        lambda 1 .privateTransfer) chi =
      (chi - ((1124073497 : F) + R0P.copyPatternValuesLiteral o lambda 1))⁻¹ := by
  constructor <;>
    rw [accumulated_filter46, row539_links46] <;>
    simp [List.foldl_cons, copyStep46, R0P.copyAccumulateEndpoint, copy_selector_row46,
      indexProbeLink45, R0P.copyLinkWeight, PTOP.TraceValidityP.helperRowR,
      PTOP.TraceValidityP.helperTermR]

/-- This row's genuine model helper cannot be read back independently of
append index, over every field and at every lambda and chi. -/
theorem row539_helper_index_sensitive46 {F : Type} [Field F]
    (o : Fin 16 → F) (lambda chi : F) :
    PTOP.TraceValidityP.helperRowR
      (PTOP.TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel 539))
        lambda 0 .privateTransfer) chi ≠
    PTOP.TraceValidityP.helperRowR
      (PTOP.TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel 539))
        lambda 1 .privateTransfer) chi := by
  rw [(row539_helper_values46 o lambda chi).1, (row539_helper_values46 o lambda chi).2]
  intro he
  have hd := inv_injective he
  have ht : (1124073496 : F) = 1124073497 := add_right_cancel (sub_right_inj.mp hd)
  have hstep : (1124073497 : F) = 1124073496 + 1 := by norm_num
  rw [hstep] at ht
  exact one_ne_zero (add_left_cancel (ht.symm.trans (add_zero _).symm))

#print axioms row539_helper_values46
#print axioms row539_helper_index_sensitive46
end I3
