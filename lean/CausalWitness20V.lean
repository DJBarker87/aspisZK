import CausalWitness20P
/- Pass 37: validity restricted to non-pole challenges.  NEW file, suffix V; imports CausalWitness20P only; no existing file edited. -/
noncomputable section
open Classical
open scoped BigOperators
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndRecord PTOP.FoldCoset PTOP.LateRowsPivot
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
attribute [local instance] Classical.propDecidable Classical.decEq



open PTOP.TypedAssemblyPivot PTOP.TypedCallPivot PTOP.CallLawPivot PTOP.SpecBoundPivot
namespace PTOP.CausalWitness20V
open PTOP.CausalWitness20P
section Field
variable {F E A B Ch C : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (base : Subfield F)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq)

/-- ADDED (replaces valid20): validity of the boundary only at the challenges that satisfy `clear`
(for the composition: the helper is clear at the decoded early challenges). -/
def validClear (clear : C → Prop) (W : C → Columns F n) : Prop :=
  ∀ i, clear i → specPassT pivot base aSource bSource (issued i) bTyped →
    boundaryValid pivot aSource bSource terminal (issued i) (W i)

/-- valid20 implies validClear for every `clear`. -/
theorem validClear_of_valid20 (clear : C → Prop) (W : C → Columns F n)
    (h : valid20 pivot base aSource bSource terminal bTyped issued W) :
    validClear pivot base aSource bSource terminal bTyped issued clear W :=
  fun i _ hp => h i hp

-- field_public_law20 with validity only at `clear` challenges and weights supported on them.
set_option maxHeartbeats 800000 in
theorem field_public_law20V (clear : C → Prop)
    (wc : C → ℚ) (hsupp : ∀ i, ¬ clear i → wc i = 0)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
      terminalDegree terminal (issued i))
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base)
    (valid : validClear pivot base aSource bSource terminal bTyped issued clear W) :
    law20 pivot base aSource bSource terminal bTyped issued wc W hW =
      publicLawT pivot base aSource bSource terminal bTyped issued wc := by
  funext o
  unfold law20 publicLawT
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : clear i
  · unfold obs20
    by_cases hp : specPassT pivot base aSource bSource (issued i) bTyped
    · simp only [obsT, hp, ↓reduceIte]
      have hu := uniform_support (valueT pivot base aSource bSource terminal (issued i) bTyped (W i) (hW i))
        (supportT pivot base terminal (issued i))
        ((Triangular.coset (sMT pivot base bSource (issued i) bTyped).ker 0).card *
          (Triangular.coset ((sE pivot aSource (issued i)).prod (sL pivot aSource (issued i))).ker 0).card)
        (fun y => by
          convert typed_count pivot base aSource bSource terminal (issued i) bTyped aTyped (degree i hp) (W i) (hW i) (valid i hc hp) hp y using 1
          · congr 1
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          · by_cases hy : y ∈ supportT pivot base terminal (issued i) <;> simp only [hy, ↓reduceIte])
        (fun y => if publishT pivot base issued i y = o then 1 else 0)
      rw [Fintype.card_prod, Nat.cast_mul] at hu
      rw [← hu]
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp <;> ring
    · simp only [obsT, hp, ↓reduceIte]
      have ha : (Fintype.card A:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hb : (Fintype.card B:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      by_cases ho : (none : PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) = o
      · simp only [ho, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
        field_simp
      · simp [ho]
  · have h0 := hsupp i hc
    simp [h0]

/-- An expectation version of the weighted field law, at `clear` challenges. -/
theorem field_expect20V (clear : C → Prop)
    (wc : C → ℚ) (hsupp : ∀ i, ¬ clear i → wc i = 0)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
      terminalDegree terminal (issued i))
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base)
    (valid : validClear pivot base aSource bSource terminal bTyped issued clear W)
    (g : PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) → ℚ) :
    (∑ c, wc c * average (fun p : A × B => g (obs20 pivot base aSource bSource terminal bTyped issued W hW c p.1 p.2))) =
      expect (publicLawT pivot base aSource bSource terminal bTyped issued wc) g := by
  rw [← field_public_law20V pivot base aSource bSource terminal bTyped issued clear wc hsupp aTyped degree W hW valid]
  unfold expect law20
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  simp only [average, Fintype.card_prod, Nat.cast_mul]
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [ite_mul, zero_mul]
  simp
  ring

end Field

#print axioms validClear_of_valid20
#print axioms field_public_law20V
#print axioms field_expect20V

end PTOP.CausalWitness20V
end
