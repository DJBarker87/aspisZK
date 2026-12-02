import ComposeCheckZeroRows

/-! One selected descriptor, after the full registry has been filtered symbolically. -/
noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F : Type} [Field F]

def copyPub (index : Nat) (variant : R0P.Variant) : R0P.Public F where
  variant := variant
  pool := List.replicate 32 0
  deploymentDomain := List.replicate 32 0
  destination := none
  fee_amount := 0
  fee_payout_token_account := fun _ => 0
  delivery_digest := fun _ => 0
  anchor_sequence := 0
  anchor := 0
  nullifier := 0
  assetId := 0
  recipient := none
  change := 0
  withdrawalAmount := none
  nextPairIndex := index
  snapshotFrontier := 0
  nextRoot := 0
  nextFrontier := 0

theorem accumulated_at11 (o : Fin 16 → F) (index : Nat) (variant : R0P.Variant) (lambda : F) :
    TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel 11)) lambda index variant =
      R0P.copyAccumulateRow (copyPub index variant) (R0P.copyPatternValuesLiteral o lambda)
        (R0P.copySelectors (R0P.rowSel 11)) ⟨0,0,0,0⟩
        ⟨1124073479, 0, 0, ⟨11, 0, 1⟩, ⟨28, 0, 1⟩⟩ := by
  change R0P.copyLinks.foldl
      (R0P.copyAccumulateRow (copyPub index variant) (R0P.copyPatternValuesLiteral o lambda)
        (R0P.copySelectors (R0P.rowSel 11))) ⟨0,0,0,0⟩ = _
  rw [copy_fold_sparse, row11_descriptor]
  rfl

theorem row11_value (o : Fin 16 → F) (index : Nat) (variant : R0P.Variant) (lambda chi : F) :
    TraceValidityP.helperRowR
      (TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel 11)) lambda index variant) chi =
    (chi - ((1124073479 : F) + R0P.copyPatternValuesLiteral o lambda 1))⁻¹ := by
  rw [accumulated_at11]
  simp [R0P.copyAccumulateRow, R0P.copyAccumulateEndpoint, selector_at, R0P.rowSel,
    R0P.copyLinkWeight, TraceValidityP.helperRowR, TraceValidityP.helperTermR]

theorem helperR_row11 (pre : EarlyRows.Columns F 10) (index : Nat)
    (variant : R0P.Variant) (lambda chi : F) :
    TraceValidityP.helperR pre index variant lambda chi (TraceModelP.physicalRow 11) =
    (chi - ((1124073479 : F) + R0P.copyPatternValuesLiteral
      (fun l : Fin 16 => pre ⟨l.val, by omega⟩ (TraceModelP.physicalRow 11)) lambda 1))⁻¹ := by
  have active : R0P.CopyActiveRow 11 := by decide
  simp only [TraceValidityP.helperR, TraceReadGeometryP.row_physical, if_pos active]
  exact row11_value _ index variant lambda chi

/-- Only the sixteen cells of pattern 1 are simplified, not the registry. -/
theorem pattern1_zero : R0P.copyPatternValuesLiteral (fun _ : Fin 16 => (0 : F)) 1 1 = 0 := by
  rw [R0P.copy_pattern_values_eq]
  norm_num [R0P.copyPatternTuple, R0P.copyPatterns, R0P.copyPattern1, Fin.sum_univ_succ]

theorem pattern1_first :
    R0P.copyPatternValuesLiteral (fun l : Fin 16 => if l = 0 then (1 : F) else 0) 1 1 = 1 := by
  rw [R0P.copy_pattern_values_eq]
  norm_num [R0P.copyPatternTuple, R0P.copyPatterns, R0P.copyPattern1, Fin.sum_univ_succ]

/-- Changing this single row changes its helper for EVERY chi. No pole,
zero-total, or validity premise is assumed in this local algebraic fact. -/
theorem row11_values_different (index : Nat) (variant : R0P.Variant) (chi : F) :
    TraceValidityP.helperRowR
      (TraceReadDecomposeP.accumulated (fun l : Fin 16 => if l = 0 then (1 : F) else 0)
        (R0P.copySelectors (R0P.rowSel 11)) 1 index variant) chi ≠
    TraceValidityP.helperRowR
      (TraceReadDecomposeP.accumulated (fun _ : Fin 16 => (0 : F))
        (R0P.copySelectors (R0P.rowSel 11)) 1 index variant) chi := by
  rw [row11_value, row11_value, pattern1_first, pattern1_zero, add_zero]
  intro h
  have he := inv_inj.mp h
  have impossible : (1 : F) = 0 := by linear_combination -he
  exact one_ne_zero impossible

#print axioms accumulated_at11
#print axioms row11_value
#print axioms helperR_row11
#print axioms pattern1_zero
#print axioms pattern1_first
#print axioms row11_values_different
end PTOP.ComposeCheckZero
end
