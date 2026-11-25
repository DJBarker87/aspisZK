import ValidJoin49j
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- The two helper-term notations differ only in multiplication order. -/
theorem helper_term_forms49 (chi v w : QM31Exact) :
    helperTerm43 chi v w = copyHelperTerm chi v w := by
  by_cases hw : w = 0 <;> simp [helperTerm43, copyHelperTerm, hw, mul_comm]

/-- Pure single-slot rational readback, including totalized poles. ADDED
uniqueness is a local finite support fact, supplied by cells_unique25'. -/
theorem slot_helper_sum49 (A : Nat → Prop) [DecidablePred A]
    (Vv Ww : Nat → QM31Exact) (chi : QM31Exact)
    (added_unique49 : ∀ i i', i < 136 → i' < 136 → A i → A i' → i = i') :
    helperTerm43 chi (∑ i ∈ Finset.range 136, if A i then Vv i else 0)
      (∑ i ∈ Finset.range 136, if A i then Ww i else 0) =
      ∑ i ∈ Finset.range 136, if A i then copyHelperTerm chi (Vv i) (Ww i) else 0 := by
  by_cases hex : ∃ i, i < 136 ∧ A i
  · obtain ⟨i0,hi0,ha⟩ := hex
    have hu : ∀ i, i < 136 → A i → i = i0 := fun i hi h => added_unique49 i i0 hi hi0 h ha
    rw [sum_single25 A Vv i0 hi0 ha hu, sum_single25 A Ww i0 hi0 ha hu,
      sum_single25 A (fun i => copyHelperTerm chi (Vv i) (Ww i)) i0 hi0 ha hu]
    exact helper_term_forms49 chi _ _
  · have hn : ∀ i, i < 136 → ¬ A i := fun i hi ha => hex ⟨i,hi,ha⟩
    rw [sum_none25 A Vv hn, sum_none25 A Ww hn,
      sum_none25 A (fun i => copyHelperTerm chi (Vv i) (Ww i)) hn]
    simp [helperTerm43]

/-- The emitted row's genuine helper is its source-order sum of individual
link terms. Uniqueness and slot bounds are discharged by fixed descriptors;
no builder-success or registry-success premise is used here. -/
theorem genuine_fold_terms49 (point opening : Nat → Polynomial QM31Exact)
    (lambda : aspis_core.field.QM31) (chi x : QM31Exact) (r : Nat) (hr : r < 1024)
    (added_point49 : ∀ i, i < 10 → (point i).eval x = if (r / 2^(9-i)) % 2 = 0 then 0 else 1)
    (append : U64) (variant : CopyVariant) :
    genuineHelper44 chi (fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
      (pointLowPolynomial point) (compressedPatternPolynomial lambda opening) append variant 136) s i).eval x) =
      (∑ i ∈ Finset.range 136, if (copyLinks[i]!).producer.row.val = r then
        copyHelperTerm chi (Vp25 lambda opening x i) (Wt25 append variant i) else 0) -
      (∑ i ∈ Finset.range 136, if (copyLinks[i]!).consumer.row.val = r then
        copyHelperTerm chi (Vc25 lambda opening x i) (Wt25 append variant i) else 0) := by
  have hf := copy_fold_eval25 point x r hr added_point49 (compressedPatternPolynomial lambda opening)
    append variant 136 le_rfl
  obtain ⟨hp0,hw0,hc0,hd0⟩ := hf 0 (by omega)
  obtain ⟨hp1,hw1,hc1,hd1⟩ := hf 1 (by omega)
  have up : ∀ j, ∀ i i', i < 136 → i' < 136 →
      ((copyLinks[i]!).producer.row.val = r ∧ (copyLinks[i]!).producer.slot.val = j) →
      ((copyLinks[i']!).producer.row.val = r ∧ (copyLinks[i']!).producer.slot.val = j) → i = i' := by
    intro j i i' hi hi' h h'
    by_contra hn
    exact (cells_unique25' i i' hi hi' hn).1 ⟨h.1.trans h'.1.symm,h.2.trans h'.2.symm⟩
  have uc : ∀ j, ∀ i i', i < 136 → i' < 136 →
      ((copyLinks[i]!).consumer.row.val = r ∧ (copyLinks[i]!).consumer.slot.val = j) →
      ((copyLinks[i']!).consumer.row.val = r ∧ (copyLinks[i']!).consumer.slot.val = j) → i = i' := by
    intro j i i' hi hi' h h'
    by_contra hn
    exact (cells_unique25' i i' hi hi' hn).2 ⟨h.1.trans h'.1.symm,h.2.trans h'.2.symm⟩
  have z4 : (0 : Fin 4).val = 0 := by decide +kernel
  have o4 : (1 : Fin 4).val = 1 := by decide +kernel
  have t4 : (2 : Fin 4).val = 2 := by decide +kernel
  have th4 : (3 : Fin 4).val = 3 := by decide +kernel
  have z2 : (0 : Fin 2).val = 0 := by decide +kernel
  have o2 : (1 : Fin 2).val = 1 := by decide +kernel
  simp only [genuineHelper44, copyPolyRow, z4, o4, t4, th4, z2, o2]
  rw [hp0,hw0,hp1,hw1,hc0,hd0,hc1,hd1]
  rw [slot_helper_sum49 _ _ _ chi (up 0), slot_helper_sum49 _ _ _ chi (up 1),
    slot_helper_sum49 _ _ _ chi (uc 0), slot_helper_sum49 _ _ _ chi (uc 1)]
  have sp := side_sum25 r (fun i => (copyLinks[i]!).producer.row.val)
    (fun i => (copyLinks[i]!).producer.slot.val) (fun i hi => (copy_slots_lt25 i hi).1)
    (fun i => copyHelperTerm chi (Vp25 lambda opening x i) (Wt25 append variant i))
  have sc := side_sum25 r (fun i => (copyLinks[i]!).consumer.row.val)
    (fun i => (copyLinks[i]!).consumer.slot.val) (fun i hi => (copy_slots_lt25 i hi).2)
    (fun i => copyHelperTerm chi (Vc25 lambda opening x i) (Wt25 append variant i))
  simp only [Vp25, Vc25, Wt25] at sp sc ⊢
  rw [sub_sub, sp, sc]

#print axioms helper_term_forms49
#print axioms slot_helper_sum49
#print axioms genuine_fold_terms49
end I3
