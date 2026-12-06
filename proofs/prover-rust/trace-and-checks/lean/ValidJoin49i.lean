import ValidJoin49h
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
attribute [local irreducible] R0P.copyLinks

/-- Flip a descriptor list correspondence and attach a named right-list
property. The list is arbitrary, so this never evaluates a fixed fold. -/
theorem forall2_flip_property49 {α β : Type} (rel : α → β → Prop) (q : β → Prop)
    (xs : List α) (ys : List β) (h : List.Forall₂ rel xs ys)
    (added_property49 : ∀ y ∈ ys, q y) :
    List.Forall₂ (fun y x => rel x y ∧ q y) ys xs := by
  induction h with
  | nil => exact .nil
  | @cons a b xs ys hab h ih =>
    exact .cons ⟨hab, added_property49 b (by simp)⟩
      (ih (fun y hy => added_property49 y (by simp [hy])))

/-- Full symbolic emitted/model row-fold match at a Boolean row.
ADDED opening and coordinate equations are local evaluation equations;
the generated descriptor, bound, and weight facts are discharged here. -/
theorem copy_fold_match49 (platform : I1.PlatformWord64)
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (opening point : Nat → Polynomial QM31Exact) (o : Fin 16 → QM31Exact)
    (b : Fin 1024) (x : QM31Exact) (append : U64) (variant : R0P.Variant)
    (added_opening49 : ∀ i : Fin 16, (opening i.val).eval x = o i)
    (added_point49 : ∀ i, i < 10 → (point i).eval x =
      if (b.val / 2^(9-i)) % 2 = 0 then 0 else 1) :
    evalCopyState49 x (copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point)
      (compressedPatternPolynomial lambda opening) append (copyVariantOf48 variant) 136) =
    PTOP.TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel b))
      (absQM31 lambda) append.val variant := by
  rw [emitted_fold_list48]
  have hh := forall2_flip_property49 LinkDescriptor48 (fun e : CopyLink => e.weight_level.val < 64)
    R0P.copyLinks copyLinks.val link_descriptors48 link_levels48
  have he := folds_match48 (fun e m => LinkDescriptor48 m e ∧ e.weight_level.val < 64)
    (evalCopyState49 x)
    (fun st e => copyStepPolynomial (pointHighPolynomial point) (pointLowPolynomial point)
      (compressedPatternPolynomial lambda opening) e (copyLinkWeight e append (copyVariantOf48 variant)) st)
    (fun st m => copyStep46 o b (absQM31 lambda) append.val variant st m)
    copyLinks.val R0P.copyLinks hh (by
      intro e m hd st
      apply copy_step_match49 _ _ _ o b (absQM31 lambda) x append variant m e hd.1 hd.2
      · exact pattern_eval48 platform lambda hlam opening o x added_opening49
      · rw [rowSelector_boolean point x b.val b.isLt added_point49,
          core.convert.num.FromUsizeU16.from_val_eq, ← hd.1.2.2.2.1]
        simp only [Fin.ext_iff]
      · rw [rowSelector_boolean point x b.val b.isLt added_point49,
          core.convert.num.FromUsizeU16.from_val_eq, ← hd.1.2.2.2.2.2.2.1]
        simp only [Fin.ext_iff]) zeroCopyPolyState
  have hz : evalCopyState49 x zeroCopyPolyState =
      (⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ : R0P.CopyRowExtension QM31Exact) := by
    apply row_ext49 <;> funext i <;> exact Polynomial.eval_zero
  rw [hz] at he
  unfold PTOP.TraceReadDecomposeP.accumulated
  simpa only [copyStep46] using he

#print axioms forall2_flip_property49
#print axioms copy_fold_match49
end I3
