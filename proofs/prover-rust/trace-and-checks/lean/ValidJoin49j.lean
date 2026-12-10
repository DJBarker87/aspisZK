import ValidJoin49i
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ComposeArithmetic23P
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

/-- Evaluation commutes with the four-field row projection. -/
theorem copy_row_fields_eval49 (st : CopyPolyState) (x : QM31Exact) :
    (fun s i => (copyPolyRow st s i).eval x) = modelRowFields44 (evalCopyState49 x st) := by
  funext s i
  fin_cases s <;> rfl

/-- Generated endpoints all lie in the fixed active selector set; this
checks only the integer descriptors, not a field-valued registry fold. -/
theorem model_link_active49 (m : R0P.CopyLink) (hm : m ∈ R0P.copyLinks) :
    R0P.CopyActiveRow m.producer.row ∧ R0P.CopyActiveRow m.consumer.row := by
  have hall : R0P.copyLinks.all (fun m => decide
      (R0P.CopyActiveRow m.producer.row ∧ R0P.CopyActiveRow m.consumer.row)) = true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp hall) m hm)

theorem foldl_identity49 {α β : Type} (xs : List α) (step : β → α → β)
    (added_step49 : ∀ a ∈ xs, ∀ st, step st a = st) (st : β) :
    xs.foldl step st = st := by
  induction xs generalizing st with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons, added_step49 a (by simp) st]
    exact ih (fun a ha => added_step49 a (by simp [ha])) st

/-- Off-active selectors force the entire model accumulated row to zero,
for arbitrary openings, append index and payment variant. -/
theorem accumulated_inactive49 (o : Fin 16 → QM31Exact) (b : Fin 1024)
    (lambda : QM31Exact) (index : Nat) (variant : R0P.Variant)
    (inactive : ¬ R0P.CopyActiveRow b) :
    PTOP.TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel b)) lambda index variant =
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ := by
  change R0P.copyLinks.foldl (copyStep46 o b lambda index variant) _ = _
  apply foldl_identity49
  intro m hm st
  have ha := model_link_active49 m hm
  have hp : m.producer.row ≠ b := fun he => inactive (he ▸ ha.1)
  have hc : m.consumer.row ≠ b := fun he => inactive (he ▸ ha.2)
  simp only [copyStep46, endpoint_miss46 b _ _ _ _ _ _ hp,
    endpoint_miss46 b _ _ _ _ _ _ hc]

/-- Active-row genuine-helper readback from the per-link/fold match.
ADDED opening/point equations are the remaining local wiring premises. -/
theorem active_helper_readback49 (platform : I1.PlatformWord64)
    (pre : Columns QM31Exact 10) (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (chi : QM31Exact) (append : U64) (variant : R0P.Variant)
    (opening point : Nat → Polynomial QM31Exact) (b : Fin 1024) (x : QM31Exact)
    (active : R0P.CopyActiveRow b)
    (clear : helperClear23 pre append.val variant (absQM31 lambda) chi)
    (added_opening49 : ∀ i : Fin 16, (opening i.val).eval x =
      pre ⟨i.val,by omega⟩ (rowBits42 b))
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
  have ha : R0P.CopyActiveRow (R0P.rowOf (rowBits42 b)) := by rwa [hb]
  have hf := copy_fold_match49 platform lambda hlam opening point
    (fun i => pre ⟨i.val,by omega⟩ (rowBits42 b)) b x append variant added_opening49 added_point49
  have he : (fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
      (pointLowPolynomial point) (compressedPatternPolynomial lambda opening)
      append (copyVariantOf48 variant) 136) s i).eval x) =
      modelRowFields44 (modelRow43 pre append.val variant (absQM31 lambda) (rowBits42 b)) := by
    rw [copy_row_fields_eval49, hf]
    simp only [modelRow43, hb]
  dsimp only
  rw [he]
  exact ⟨rowClear44_true _ _,
    model_helper_genuine44 pre append.val variant (absQM31 lambda) chi (rowBits42 b) ha⟩

/-- Active-row genuine-helper readback without any `helperClear23` hypothesis. -/
theorem active_helper_readback49_total (platform : I1.PlatformWord64)
    (pre : Columns QM31Exact 10) (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (chi : QM31Exact) (append : U64) (variant : R0P.Variant)
    (opening point : Nat → Polynomial QM31Exact) (b : Fin 1024) (x : QM31Exact)
    (active : R0P.CopyActiveRow b)
    (added_opening49 : ∀ i : Fin 16, (opening i.val).eval x =
      pre ⟨i.val,by omega⟩ (rowBits42 b))
    (added_point49 : ∀ i, i < 10 → (point i).eval x =
      if (b.val / 2^(9-i)) % 2 = 0 then 0 else 1) :
    let row := fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
      (pointLowPolynomial point) (compressedPatternPolynomial lambda opening)
      append (copyVariantOf48 variant) 136) s i).eval x
    PTOP.TraceValidityP.helperR pre append.val variant (absQM31 lambda) chi (rowBits42 b) =
      genuineHelper44 chi row := by
  have hb : R0P.rowOf (rowBits42 b) = b := by
    rw [rowBits42_physical47, PTOP.TraceReadGeometryP.row_physical]
  have ha : R0P.CopyActiveRow (R0P.rowOf (rowBits42 b)) := by rwa [hb]
  have hf := copy_fold_match49 platform lambda hlam opening point
    (fun i => pre ⟨i.val,by omega⟩ (rowBits42 b)) b x append variant added_opening49 added_point49
  have he : (fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
      (pointLowPolynomial point) (compressedPatternPolynomial lambda opening)
      append (copyVariantOf48 variant) 136) s i).eval x) =
      modelRowFields44 (modelRow43 pre append.val variant (absQM31 lambda) (rowBits42 b)) := by
    rw [copy_row_fields_eval49, hf]
    simp only [modelRow43, hb]
  dsimp only
  rw [he]
  exact model_helper_genuine44 pre append.val variant (absQM31 lambda) chi (rowBits42 b) ha

#print axioms copy_row_fields_eval49
#print axioms model_link_active49
#print axioms foldl_identity49
#print axioms accumulated_inactive49
#print axioms active_helper_readback49
#print axioms active_helper_readback49_total
end I3
