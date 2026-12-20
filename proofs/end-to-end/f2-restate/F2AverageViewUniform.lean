import F2AverageViewSupport

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisE2E.F2Average.Sim
open F2Morning HonestCall
open ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate50P (PC50)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open V1Close (PublicProtocol)
open AspisRR.RealWitnessGame
open Classical

open F2Keyed WitnessHardnessN1
open AspisRR.RealSwap (mass_partition)
open PTOP.T1AssemblyPivot (indicator)
variable {I A Z : Type} {D : I → Type} (Phi : Law I) (L : ∀ i, Law (D i))
    (v : I → A) (aux : ∀ i, D i → Z) (kernel : A → (Z → Prop) → ℚ)
    (h : ∀ i test, (L i).mass (fun d => test (aux i d)) = kernel (v i) test)

include h in
theorem on_fibre (test : Z → Prop) (B : I → Prop) (a : A) :
    (Law.sigmaD Phi L).mass (fun w => (B w.1 ∧ test (aux w.1 w.2)) ∧ v w.1 = a) =
      kernel a test * Phi.mass (fun i => B i ∧ v i = a) := by
  rw [sigmaD_mass Phi L (fun i d => (B i ∧ test (aux i d)) ∧ v i = a), mass_expectation Phi]
  change expectation Phi (fun i => (L i).mass (fun d => (B i ∧ test (aux i d)) ∧ v i = a)) = _
  unfold expectation
  rw [← listExpect_mul]
  apply congrArg (listExpect Phi.weights)
  funext i
  by_cases ha : B i ∧ v i = a
  · simp only [ha.1, ha.2, true_and, and_true, h]
    simp [indicator]
  · rw [AspisRR.RealHidden.mass_zero _ _ (fun _ he => ha ⟨he.1.1,he.2⟩)]
    simp [indicator, ha]

include h in
theorem conditional_uniform (key : I → Key) (hu : KeyUniformIndep Phi key v) :
    KeyUniformIndep (Law.sigmaD Phi L) (fun w => key w.1) (fun w => aux w.1 w.2) := by
  intro k test
  have part (B : I → Prop) := mass_partition (Law.sigmaD Phi L) (fun w => v w.1)
    (fun w => B w.1 ∧ test (aux w.1 w.2))
  have hr := part (fun _ => True)
  rw [part (fun i => key i = k)]
  conv_rhs =>
    arg 1
    rw [show (fun w : Σ i, D i => test (aux w.1 w.2)) =
      (fun w => True ∧ test (aux w.1 w.2)) by simp only [true_and], hr]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [on_fibre Phi L v aux kernel h test (fun i => key i = k),
    on_fibre Phi L v aux kernel h test (fun _ => True), hu k (fun w => w = a)]
  simp only [true_and, mul_div_assoc]

#print axioms on_fibre
#print axioms conditional_uniform

end AspisE2E.F2Average.Sim
