import AspisPrivacyCertificate63_69u

noncomputable section
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
attribute [local irreducible] nativeG063 Finset.sum

/-- Event probabilities on a nonempty finite uniform space lie in [0,1]. -/
theorem uniform_mass_unit69 {X : Type} [Fintype X] [Nonempty X] (event : X → Prop) :
    0 ≤ mass (uniform : X → ℚ) event ∧ mass (uniform : X → ℚ) event ≤ 1 := by
  constructor
  · exact mass_nonneg _ (fun x => uniform_nonneg51 x) event
  · unfold mass
    rw [← sum_uniform51 (X := X)]
    apply Finset.sum_le_sum
    intro x _
    split_ifs
    · exact le_rfl
    · exact uniform_nonneg51 x

/-- Uniform averaging preserves the unit interval. The ADDED pointwise
input is supplied by the concrete baseline theorem when used below. -/
theorem uniform_mean_unit69 {X : Type} [Fintype X] [Nonempty X] (f : X → ℚ)
    (unit_added : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∑ x, uniform x * f x) ∧ (∑ x, uniform x * f x) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun x _ => mul_nonneg (uniform_nonneg51 x) (unit_added x).1)
  · rw [← sum_uniform51 (X := X)]
    apply Finset.sum_le_sum
    intro x _
    exact (mul_le_mul_of_nonneg_left (unit_added x).2 (uniform_nonneg51 x)).trans_eq (mul_one _)

/-- The EXACT native signed test is bounded by one. The local named
baseline-unit antecedent has a supplier for baselineInput62 in 69u. -/
theorem nativeGap_bounded69 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ)
    (baseline_unit_added : ∀ pc, 0 ≤ baseline pc ∧ baseline pc ≤ 1) (c : PC50) :
    |nativeGap69 s0 store publish0 d baseline c| ≤ 1 := by
  have real_unit_added := uniform_mean_unit69
    (fun x : ↥(AD57 s0 store) → State => mass (uniform : (Fin 28427056 → State) → ℚ)
      (fun u => nativeG063 s0 store publish0 d (x,c,u) = true))
    (fun x => uniform_mass_unit69 _)
  have base_unit_added := uniform_mean_unit69
    (fun x : ↥(AD57 s0 store) → State => baseline (x,c)) (fun x => baseline_unit_added (x,c))
  unfold nativeGap69
  apply abs_le.mpr
  constructor <;> linarith [real_unit_added.1,real_unit_added.2,base_unit_added.1,base_unit_added.2]

#print axioms uniform_mass_unit69
#print axioms uniform_mean_unit69
#print axioms nativeGap_bounded69
end PTOP.AspisPrivacyCertificate62
