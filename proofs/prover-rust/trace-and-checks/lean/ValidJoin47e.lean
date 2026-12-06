import ValidJoin47c
noncomputable section
open scoped BigOperators
namespace I3
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.TraceModelP PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42

/-- Equality of the two fixed 64-word active tables. -/
theorem active_masks_model47 (b : Fin 64) :
    (activeRowMasks[b.val]!).val = R0P.copyActiveRowMasks b := by
  unfold R0P.copyActiveRowMasks activeRowMasks
  fin_cases b <;> decide +kernel

/-- The off-active field of LaneSums31 is discharged for the encoded
model witness, without any input binding, shape, clear guard or row premise. -/
theorem model_helper_off_active47 {E : Type} [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (pre : Columns QM31Exact 10) (index : Nat) (variant : R0P.Variant)
    (lambda chi : QM31Exact) :
    (∑ r ∈ Finset.range 1024,
      if (activeRowMasks[r / 16]!).val.testBit (r % 16) = true then 0 else
        colCell23 (encodeColumns42 (witnessAt23 pivot g pre index variant lambda chi)) 26 r) = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  have hlt : r < 1024 := Finset.mem_range.mp hr
  by_cases ha : (activeRowMasks[r / 16]!).val.testBit (r % 16) = true
  · exact if_pos ha
  rw [if_neg ha]
  have hc := encodeColumns42_cells (witnessAt23 pivot g pre index variant lambda chi)
    (⟨26,by decide⟩ : Fin 29) (rowBits42 ⟨r,hlt⟩)
  simp only [rowIndex_bits42, Fin.val_mk] at hc
  rw [hc]
  change PTOP.TraceValidityP.helperR pre index variant lambda chi (rowBits42 ⟨r,hlt⟩) = 0
  apply model_helper_inactive44
  rw [rowBits42_physical47, PTOP.TraceReadGeometryP.row_physical]
  intro hactive
  apply ha
  rw [active_masks_model47 ⟨r / 16,by omega⟩]
  exact hactive


#print axioms active_masks_model47
#print axioms model_helper_off_active47
end I3
