import ValidJoin49f
import ValidJoin49g
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

/-- Evaluation projection from the symbolic polynomial state to four bounded
model arrays; no table is evaluated. -/
def evalCopyState49 (x : QM31Exact) (st : CopyPolyState) : R0P.CopyRowExtension QM31Exact :=
  ⟨fun i => (st.pv i.val).eval x, fun i => (st.pw i.val).eval x,
   fun i => (st.cv i.val).eval x, fun i => (st.cw i.val).eval x⟩

/-- A single descriptor-corresponding fold step. ADDED pattern and selector
facts are local evaluation equations, later supplied at each Boolean row. -/
theorem copy_step_match49 (high low pattern : Nat → Polynomial QM31Exact)
    (o : Fin 16 → QM31Exact) (b : Fin 1024) (lambda x : QM31Exact)
    (append : U64) (variant : R0P.Variant) (m : R0P.CopyLink) (e : CopyLink)
    (added_descriptor49 : LinkDescriptor48 m e) (added_level49 : e.weight_level.val < 64)
    (added_pattern49 : ∀ p : Fin 14, (pattern p.val).eval x = R0P.copyPatternValuesLiteral o lambda p)
    (added_producer_selector49 : (rowSelectorPolynomial high low
      (core.convert.num.FromUsizeU16.from e.producer.row)).eval x = if m.producer.row = b then 1 else 0)
    (added_consumer_selector49 : (rowSelectorPolynomial high low
      (core.convert.num.FromUsizeU16.from e.consumer.row)).eval x = if m.consumer.row = b then 1 else 0)
    (st : CopyPolyState) :
    evalCopyState49 x (copyStepPolynomial high low pattern e
      (copyLinkWeight e append (copyVariantOf48 variant)) st) =
      copyStep46 o b lambda append.val variant (evalCopyState49 x st) m := by
  have hw := copy_link_weight_match49 m e added_descriptor49 added_level49 append variant
  obtain ⟨htag,hkind,hlevel,hpr,hps,hpp,hcr,hcs,hcp⟩ := added_descriptor49
  have ht : baseToQ (absM31 e.tag) = (m.tag : QM31Exact) := by rw [base_word_nat44, ← htag]
  have hpe : (pattern e.producer.pattern.val).eval x =
      R0P.copyPatternValuesLiteral o lambda m.producer.pattern := by rw [← hpp]; exact added_pattern49 _
  have hce : (pattern e.consumer.pattern.val).eval x =
      R0P.copyPatternValuesLiteral o lambda m.consumer.pattern := by rw [← hcp]; exact added_pattern49 _
  rw [hw]
  apply row_ext49
  · funext i
    simp only [evalCopyState49, copyStepPolynomial, if_pos i.isLt,
      core.convert.num.FromUsizeU8.from_val_eq]
    rw [endpoint_value_eval49 _ _ _ _ _ e.producer.slot.val m.producer b i hps.symm added_producer_selector49]
    simp only [copyStep46, evalCopyState49, endpoint_values49]
    rw [ht, hpe]
  · funext i
    simp only [evalCopyState49, copyStepPolynomial, if_pos i.isLt,
      core.convert.num.FromUsizeU8.from_val_eq]
    rw [endpoint_weight_eval49 _ _ _ _ e.producer.slot.val m.producer b i hps.symm added_producer_selector49]
    simp only [copyStep46, evalCopyState49, endpoint_weights49]
  · funext i
    simp only [evalCopyState49, copyStepPolynomial, if_pos i.isLt,
      core.convert.num.FromUsizeU8.from_val_eq]
    rw [endpoint_value_eval49 _ _ _ _ _ e.consumer.slot.val m.consumer b i hcs.symm added_consumer_selector49]
    simp only [copyStep46, evalCopyState49, endpoint_values49]
    rw [ht, hce]
  · funext i
    simp only [evalCopyState49, copyStepPolynomial, if_pos i.isLt,
      core.convert.num.FromUsizeU8.from_val_eq]
    rw [endpoint_weight_eval49 _ _ _ _ e.consumer.slot.val m.consumer b i hcs.symm added_consumer_selector49]
    simp only [copyStep46, evalCopyState49, endpoint_weights49]

#print axioms copy_step_match49
end I3
