import SatNativePowers
import SatPaymentPole
import ValidJoin49j
import ValidJoin49p

noncomputable section
namespace PTOP.Satisfier.NativePole
open I3 Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
attribute [local irreducible] R0P.copyLinks patternPowerTable R0P.copyPatterns

/-- The lambda-compression readback is symbolic in all sixteen openings.
ADDED opening_eval48 names the local polynomial evaluation antecedent. -/
theorem pattern_eval
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (opening : Nat → Polynomial QM31Exact) (o : Fin 16 → QM31Exact) (x : QM31Exact)
    (added_opening_eval48 : ∀ i : Fin 16, (opening i.val).eval x = o i) (p : Fin 14) :
    (compressedPatternPolynomial lambda opening p.val).eval x =
      R0P.copyPatternValuesLiteral o (absQM31 lambda) p := by
  rw [R0P.copy_pattern_values_eq]
  unfold compressedPatternPolynomial
  rw [if_pos p.isLt]
  unfold patternPrefixPolynomial
  rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hk,hc,hoff⟩ := pattern_descriptors48 p i
  unfold patternCellPolynomial
  by_cases hkind : (R0P.copyPatterns p).kinds i = 1
  · have hekind : (copyPatterns[p.val]!).kinds[i.val]! = 1#u8 :=
      UScalar.eq_of_val_eq (hk.symm.trans hkind)
    rw [if_pos hekind, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_C, pattern_power_table lambda hlam i.val i.isLt,
      core.convert.num.FromUsizeU8.from_val_eq, ← hc, added_opening_eval48,
      base_word_nat44, ← hoff]
    simp only [R0P.copyPatternTuple, if_pos hkind]
  · have hekind : (copyPatterns[p.val]!).kinds[i.val]! ≠ 1#u8 := by
      intro he
      apply hkind
      exact hk.trans (congrArg UScalar.val he)
    rw [if_neg hekind, Polynomial.eval_zero]
    simp only [R0P.copyPatternTuple, if_neg hkind, mul_zero]

/-- Full symbolic emitted/model row-fold match at a Boolean row.
ADDED opening and coordinate equations are local evaluation equations;
the generated descriptor, bound, and weight facts are discharged here. -/
theorem copy_fold_match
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
      · exact pattern_eval lambda hlam opening o x added_opening49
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

/-- At lambda zero the exact native row is independent of every opening.
No concrete registry fold is evaluated. -/
theorem native_row44 (opening point : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i, i < 10 → (point i).eval x =
      if ((44 : Nat) / 2^(9-i)) % 2 = 0 then 0 else 1) :
    evalCopyState49 x (copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point)
      (compressedPatternPolynomial (emittedRep42 0) opening) 0#u64 .PrivateTransfer 136) =
      (⟨![((1124073481 : Nat) : QM31Exact),((1124073483 : Nat) : QM31Exact)],
        ![1,1],![0,0],![0,0]⟩ : R0P.CopyRowExtension QM31Exact) := by
  have h := copy_fold_match (emittedRep42 0) (emitted_rep_canonical49 0)
    opening point (fun i => (opening i.val).eval x) (44 : Fin 1024) x
    0#u64 .privateTransfer (fun _ => rfl) hp
  rw [abs_emittedRep42,Pole.accumulated_zero] at h
  simp only [show (0#u64).val = 0 from rfl] at h
  rw [Pole.tagRow44] at h
  exact h

/-- Cleared residual of the actual native polynomial row, for every helper. -/
theorem native_residual44 (opening point : Nat → Polynomial QM31Exact)
    (helper : Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i, i < 10 → (point i).eval x =
      if ((44 : Nat) / 2^(9-i)) % 2 = 0 then 0 else 1) :
    (copyResidualPolynomial ((1124073481 : Nat) : QM31Exact) helper
      (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point)
        (compressedPatternPolynomial (emittedRep42 0) opening) 0#u64 .PrivateTransfer 136))).eval x =
      2*((1124073481 : Nat) : QM31Exact)^2 := by
  let st := copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point)
    (compressedPatternPolynomial (emittedRep42 0) opening) 0#u64 .PrivateTransfer 136
  have fields : ∀ s i, (copyPolyRow st s i).eval x =
      modelRowFields44 (⟨![((1124073481 : Nat) : QM31Exact),((1124073483 : Nat) : QM31Exact)],
        ![1,1],![0,0],![0,0]⟩ : R0P.CopyRowExtension QM31Exact) s i := by
    intro s i
    have e := congrFun (congrFun (copy_row_fields_eval49 st x) s) i
    rw [native_row44 opening point x hp] at e
    exact e
  change (copyResidualPolynomial _ helper (copyPolyRow st)).eval x = _
  rw [copy_residual_eval44]
  simp_rw [fields]
  change copyResidualFormula ((1124073481 : Nat) : QM31Exact) (helper.eval x)
    ((1124073481 : Nat) : QM31Exact) ((1124073483 : Nat) : QM31Exact) 0 0 1 1 0 0 = _
  rw [Pole.tag_gap]
  generalize ((1124073481 : Nat) : QM31Exact) = chi
  simp [copyResidualFormula]
  <;> ring

#print axioms native_residual44
#print axioms pattern_eval
#print axioms copy_fold_match
#print axioms native_row44
end PTOP.Satisfier.NativePole
end
