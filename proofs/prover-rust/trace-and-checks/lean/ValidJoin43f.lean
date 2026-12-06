import ValidJoin43a
noncomputable section
namespace I3
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.LinkModelPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- The concrete witnessAt23 satisfies the witness-balanced field of
MaskNoninterferenceAt for every lambda and chi. The model's adjusted dependent
cell is retained; no raw-compiled balance is assumed. -/
theorem witness_at_balanced43 {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (hshape : PTOP.TraceReadsP.TerminalShape pivot g) (hpivot : pivot ∉ g.inactive)
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant) (lambda chi : F) :
    ∀ i, inactiveLAt pivot g.inactive ((witnessAt23 pivot g pre index variant lambda chi) (uLane i)) = 0 := by
  apply PTOP.TraceValidityP.balanced_of_lanes pivot g _
  · intro l
    have hl : (⟨l.val, by omega⟩ : Fin 29) ≠ 26 := by
      intro h
      have hv := congrArg Fin.val h
      change l.val = 26 at hv
      have hb := l.isLt
      omega
    have hw : witnessAt23 pivot g pre index variant lambda chi ⟨l.val, by omega⟩ =
        PTOP.TraceValidityP.adjustedTrace pivot g pre ⟨l.val, by omega⟩ := by
      funext r
      simp only [witnessAt23, if_neg hl]
    rw [hw]
    exact PTOP.TraceValidityP.adjusted_trace_balanced pivot g hpivot pre l
  · have hw : witnessAt23 pivot g pre index variant lambda chi 26 =
        PTOP.TraceValidityP.helperR pre index variant lambda chi := by
      funext r
      simp [witnessAt23]
    rw [hw]
    exact PTOP.TraceValidityP.helper_balanced pivot g hshape pre index variant lambda chi

#print axioms witness_at_balanced43
end I3
