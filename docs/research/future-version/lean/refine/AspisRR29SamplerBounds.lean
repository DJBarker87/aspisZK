import AspisRowStarts
import QueryScanModelFailure

/-! The selected independent-answer estimate supplied by the existing model
bounds. Selection may depend on the answer; algebraic parameters are fixed
before that answer. This is not yet an attachment of an arbitrary Prove_h
Program or of its final-adaptive transcript to these four bad sets. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.SamplerBounds
open FS AspisR1 AspisR1.ConcreteBinding
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisPool.AlgorithmicCircleDecoderV7 Polynomial
variable {A E : Type} [Fintype A] [Field E] [Fintype E] [DecidableEq E]
  [Algebra (ZMod AspisCircleGroupOrder.P) E]
attribute [local instance] Classical.propDecidable

/-- One of the four existing opening bad sets, selected after the answer.
There is no extra selected-event probability hypothesis. -/
def openingEvent (input : A ≃ Fin (2^256))
    (output : Fin (AspisCircleGroupOrder.P^8) ≃ E)
    (outputNZ : Fin (AspisCircleGroupOrder.P^8-1) ≃ {x : E // x ≠ 0})
    (W : Fin 29 → InitialWord E) (F : Fin 6 → Functional E) (F0 : Functional E)
    (Y : Fin 6 → Fin 29 → E) (V : FinalWord E) (c0 gamma alpha0 : E)
    (w : Fin 1024 → E) (p0 p1 : E[X]) (a : A) : Fin 4 → Prop
  | 0 => OpeningSamplerBound.gammaSample input outputNZ a ∈ gammaBad W F Y
  | 1 => OpeningSamplerBound.sample input output a ∈ kappaBad W F F0 Y c0 gamma
  | 2 => OpeningSamplerBound.sample input output a ∈ firstBad W gamma w p0
  | 3 => OpeningSamplerBound.sample input output a ∈ secondBad W V gamma alpha0 w p1

private theorem four_cover (e : Fin 4 → Prop) (i : Fin 4) :
    e i → e 0 ∨ e 1 ∨ e 2 ∨ e 3 := by
  intro h
  fin_cases i
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Arbitrary answer-dependent selection costs at most the SUM of the four
existing opening estimates. No independence between these four tests is used. -/
theorem selected_opening_mass (input : A ≃ Fin (2^256))
    (output : Fin (AspisCircleGroupOrder.P^8) ≃ E)
    (outputNZ : Fin (AspisCircleGroupOrder.P^8-1) ≃ {x : E // x ≠ 0})
    (W : Fin 29 → InitialWord E) (F : Fin 6 → Functional E) (F0 : Functional E)
    (Y : Fin 6 → Fin 29 → E) (V : FinalWord E) (c0 gamma alpha0 : E)
    (w : Fin 1024 → E) (p0 p1 : E[X])
    (degree0 : p0.natDegree ≤ 6) (degree1 : p1.natDegree ≤ 6)
    (select : A → Fin 4) :
    mean (fun a => indicator (openingEvent input output outputNZ W F F0 Y V
      c0 gamma alpha0 w p0 p1 a (select a))) ≤ OpeningSamplerBound.openingCap := by
  let ev := openingEvent input output outputNZ W F F0 Y V c0 gamma alpha0 w p0 p1
  have pointwise (a : A) : indicator (ev a (select a)) ≤
      indicator (ev a 0) + indicator (ev a 1) + indicator (ev a 2) + indicator (ev a 3) := by
    have inclusion := four_cover (ev a) (select a)
    have hi := (indicator_mono inclusion).trans
      ((indicator_or_le _ _).trans (add_le_add (le_refl _) ((indicator_or_le _ _).trans
        (add_le_add (le_refl _) (indicator_or_le _ _)))))
    linarith
  have union := mean_mono pointwise
  rw [mean_add, mean_add, mean_add] at union
  have hg := OpeningSamplerBound.gamma_mass_le input outputNZ W F Y
  have hk := OpeningSamplerBound.kappa_mass_le input output W F F0 Y c0 gamma
  have hf := OpeningSamplerBound.first_mass_le input output W gamma w p0 degree0
  have hs := OpeningSamplerBound.second_mass_le input output W V gamma alpha0 w p1 degree1
  change mean (fun a => indicator (ev a (select a))) ≤ _
  change mean (fun a => indicator (ev a 0)) ≤ _ at hg
  change mean (fun a => indicator (ev a 1)) ≤ _ at hk
  change mean (fun a => indicator (ev a 2)) ≤ _ at hf
  change mean (fun a => indicator (ev a 3)) ≤ _ at hs
  unfold OpeningSamplerBound.openingCap
  linarith

/-- The opening allowance is already one of the EXISTING row-start caps. -/
theorem opening_le_capMax : OpeningSamplerBound.openingCap ≤ AspisPerStep.RowStarts.capMax := by
  unfold AspisPerStep.RowStarts.capMax
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

/-- Sum of the existing opening and exhaustion allowances. The exhaustion
term is not misidentified with a decoded-start probability. -/
theorem opening_scan_allowance :
    OpeningSamplerBound.openingCap + QueryScanModelFailure.failureProbability (2^18) <
      1 / (2:ℚ)^199 + 1 / (2:ℚ)^454 :=
  add_lt_add_of_lt_of_le OpeningSamplerBound.openingCap_lt_two_neg_199
    QueryScanModelFailure.exhaustion_bound

attribute [local irreducible] OpeningSamplerBound.openingCap
  QueryScanModelFailure.failureProbability openingEvent

/-- The selected opening event with the model's separate scan allowance.
This retains the distinction between an answer-event mean and the scan's
finite-word failure probability. -/
theorem selected_opening_with_scan (input : A ≃ Fin (2^256))
    (output : Fin (AspisCircleGroupOrder.P^8) ≃ E)
    (outputNZ : Fin (AspisCircleGroupOrder.P^8-1) ≃ {x : E // x ≠ 0})
    (W : Fin 29 → InitialWord E) (F : Fin 6 → Functional E) (F0 : Functional E)
    (Y : Fin 6 → Fin 29 → E) (V : FinalWord E) (c0 gamma alpha0 : E)
    (w : Fin 1024 → E) (p0 p1 : E[X])
    (degree0 : p0.natDegree ≤ 6) (degree1 : p1.natDegree ≤ 6)
    (select : A → Fin 4) :
    mean (fun a => indicator (openingEvent input output outputNZ W F F0 Y V
      c0 gamma alpha0 w p0 p1 a (select a))) +
        QueryScanModelFailure.failureProbability (2^18) <
      1 / (2:ℚ)^199 + 1 / (2:ℚ)^454 :=
  lt_of_le_of_lt (add_le_add (selected_opening_mass input output outputNZ W F F0 Y V
    c0 gamma alpha0 w p0 p1 degree0 degree1 select)
      (le_refl (QueryScanModelFailure.failureProbability (2^18)))) opening_scan_allowance

#check @selected_opening_mass
#print axioms selected_opening_mass
#check opening_le_capMax
#print axioms opening_le_capMax
#check opening_scan_allowance
#print axioms opening_scan_allowance
#check @selected_opening_with_scan
#print axioms selected_opening_with_scan
end AspisRR.SamplerBounds
end
