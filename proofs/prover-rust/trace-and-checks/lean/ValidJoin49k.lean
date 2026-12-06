import ValidJoin49j
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
attribute [local irreducible] R0P.copyLinks encodeColumns42 actualSelectedPolynomial claimAtPolynomial

/-- The fixed active selector excludes the dependent overwrite at row1023. -/
theorem active_lt_last49 (b : Fin 1024) (active : R0P.CopyActiveRow b) : b.val < 1023 := by
  have hlast : ¬ R0P.CopyActiveRow (1023 : Fin 1024) := by decide +kernel
  by_contra hn
  have he : b = 1023 := Fin.ext (by have := b.isLt; omega)
  exact hlast (he ▸ active)

/-- Off-active readback, including both genuine-helper value and clearance.
The selector proof is independent of openings and of the clear guard. -/
theorem inactive_helper_readback49 (platform : I1.PlatformWord64)
    (pre : Columns QM31Exact 10) (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (chi : QM31Exact) (append : U64) (variant : R0P.Variant)
    (opening point : Nat → Polynomial QM31Exact) (b : Fin 1024) (x : QM31Exact)
    (inactive : ¬ R0P.CopyActiveRow b)
    (added_point49 : ∀ i, i < 10 → (point i).eval x =
      if (b.val / 2^(9-i)) % 2 = 0 then 0 else 1) :
    let row := fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
      (pointLowPolynomial point) (compressedPatternPolynomial lambda opening)
      append (copyVariantOf48 variant) 136) s i).eval x
    rowClear44 chi row ∧
      PTOP.TraceValidityP.helperR pre append.val variant (absQM31 lambda) chi (rowBits42 b) =
        genuineHelper44 chi row := by
  have hb : R0P.rowOf (rowBits42 b) = b := by
    rw [rowBits42_physical47, PTOP.TraceReadGeometryP.row_physical]
  have hi : ¬ R0P.CopyActiveRow (R0P.rowOf (rowBits42 b)) := by rwa [hb]
  have hf := copy_fold_match49 platform lambda hlam opening point
    (fun i => (opening i.val).eval x) b x append variant (fun _ => rfl) added_point49
  have he : (fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
      (pointLowPolynomial point) (compressedPatternPolynomial lambda opening)
      append (copyVariantOf48 variant) 136) s i).eval x) =
      modelRowFields44 (⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ : R0P.CopyRowExtension QM31Exact) := by
    rw [copy_row_fields_eval49, hf, accumulated_inactive49 _ b _ _ _ inactive]
  dsimp only
  rw [he]
  constructor
  · constructor <;> intro i h <;> exact False.elim (h rfl)
  · rw [model_helper_inactive44 pre append.val variant (absQM31 lambda) chi (rowBits42 b) hi]
    simp [genuineHelper44, modelRowFields44, helperTerm43]

/-- Readback of the encoded witness helper lane at any Boolean row. -/
theorem helper_lane_eval49 {E : Type} [Field E]
    (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (pre : Columns QM31Exact 10) (index : Nat) (variant : R0P.Variant) (lambda chi : QM31Exact)
    (point : Nat → Polynomial QM31Exact) (b : Fin 1024) (x : QM31Exact)
    (added_point49 : ∀ i, i < 10 → (point i).eval x =
      if (b.val / 2^(9-i)) % 2 = 0 then 0 else 1) :
    (actualSelectedPolynomial (encodeColumns42 (witnessAt23 pivot pub pre index variant lambda chi))
      (fun i => point i.val) 26).eval x =
      PTOP.TraceValidityP.helperR pre index variant lambda chi (rowBits42 b) := by
  rw [hph_lane27, claimAt_eval23 _ point x b.val b.isLt added_point49 0 26 (by omega) (by omega)]
  rw [statementRow23_zero]
  have he := encodeColumns42_cells (witnessAt23 pivot pub pre index variant lambda chi)
    (26 : Fin 29) (rowBits42 b)
  simp only [rowIndex_bits42] at he
  have h26 : (26 : Fin 29).val = 26 := by decide
  rw [h26] at he
  rw [he]
  rfl

/-- On active rows every encoded trace opening is the original pre cell;
the dependent overwrite is excluded by the fixed selector. -/
theorem active_opening_eval49 {E : Type} [Field E]
    (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (pre : Columns QM31Exact 10) (index : Nat) (variant : R0P.Variant) (lambda chi : QM31Exact)
    (point : Nat → Polynomial QM31Exact) (b : Fin 1024) (x : QM31Exact)
    (active : R0P.CopyActiveRow b)
    (added_point49 : ∀ i, i < 10 → (point i).eval x =
      if (b.val / 2^(9-i)) % 2 = 0 then 0 else 1) (i : Fin 16) :
    (selectedOpeningPolynomial
      (actualSelectedPolynomial (encodeColumns42 (witnessAt23 pivot pub pre index variant lambda chi))
        (fun i => point i.val)) 0 i.val).eval x = pre ⟨i.val,by omega⟩ (rowBits42 b) := by
  rw [hz_lane27 _ _ i.val i.isLt,
    claimAt_eval23 _ point x b.val b.isLt added_point49 0 i.val (by omega) (by omega)]
  rw [statementRow23_zero]
  have he := encodeColumns42_cells (witnessAt23 pivot pub pre index variant lambda chi)
    (⟨i.val,by omega⟩ : Fin 29) (rowBits42 b)
  simp only [rowIndex_bits42] at he
  rw [he]
  have hn : (⟨i.val,by omega⟩ : Fin 29) ≠ 26 := by intro h; have := congrArg Fin.val h; have := i.isLt; simp only [Fin.val_mk] at *; omega
  simp only [witnessAt23, if_neg hn]
  exact adjusted_trace_used44 pivot pub shape pre i (rowBits42 b)
    (by rw [rowIndex_bits42]; exact active_lt_last49 b active)

#print axioms active_lt_last49
#print axioms inactive_helper_readback49
#print axioms helper_lane_eval49
#print axioms active_opening_eval49
end I3
