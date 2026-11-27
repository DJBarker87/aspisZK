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

/-- helperClear23 supplies the four weight-sensitive denominator conditions
for each active row. -/
theorem model_clear_row43 {F : Type} [Field F]
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (lambda chi : F) (clear : helperClear23 pre index variant lambda chi)
    (r : TraceRows) (active : R0P.CopyActiveRow (R0P.rowOf r)) :
    (∀ k, (modelRow43 pre index variant lambda r).producerWeights k ≠ 0 →
      chi ≠ (modelRow43 pre index variant lambda r).producerValues k) ∧
    (∀ k, (modelRow43 pre index variant lambda r).consumerWeights k ≠ 0 →
      chi ≠ (modelRow43 pre index variant lambda r).consumerValues k) :=
  clear r active

#print axioms model_clear_row43
end I3
