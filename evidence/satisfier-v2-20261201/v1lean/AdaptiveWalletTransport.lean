import AspisPrivacyCertificate63_69mc
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62.AdaptiveWallet
open PrivacyGame PrivacyGame.Chain
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55dP PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.sum Fintype.card Finset.univ mass weightK51
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] {n : Nat}

def signedGap (event : Space A State PC50 n → Prop)
    (baseline : ((A → State) × PC50) → ℚ) (c : PC50) : ℚ :=
  ∑ h : A → State, uniform h *
    (mass (uniform : (Fin n → State) → ℚ) (fun u => event (h,c,u)) - baseline (h,c))

theorem gap_identity (event : Space A State PC50 n → Prop)
    (baseline : ((A → State) × PC50) → ℚ) (mu : PC50 → ℚ) :
    mass (weightK51 (A := A) (B := State) (N := n) mu) event -
      ∑ pc : (A → State) × PC50, (uniform pc.1 * mu pc.2) * baseline pc =
      ∑ c, mu c * signedGap event baseline c := by
  rw [mass_spaceK55 mu event]
  simp only [signedGap,Fintype.sum_prod_type,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem gap_bounded (event : Space A State PC50 n → Prop)
    (baseline : ((A → State) × PC50) → ℚ)
    (unit : ∀ pc, 0 ≤ baseline pc ∧ baseline pc ≤ 1) (c : PC50) :
    |signedGap event baseline c| ≤ 1 := by
  have hr := uniform_mean_unit69
    (fun h : A → State => mass (uniform : (Fin n → State) → ℚ) (fun u => event (h,c,u)))
    (fun h => uniform_mass_unit69 _)
  have hb := uniform_mean_unit69 (fun h : A → State => baseline (h,c)) (fun h => unit (h,c))
  unfold signedGap
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact abs_le.mpr ⟨by linarith [hr.1,hr.2,hb.1,hb.2],by linarith [hr.1,hr.2,hb.1,hb.2]⟩

/-- The conditioned adaptive chain is the remaining input; no Hit premise is
introduced. This is exactly the existing wallet deconditioning charge. -/
theorem numeric_charged (event : Space A State PC50 n → Prop)
    (baseline : ((A → State) × PC50) → ℚ)
    (unit : ∀ pc, 0 ≤ baseline pc ∧ baseline pc ≤ 1)
    (Q1 Q2 : Nat) (epsChk : ℚ) (eps_nonneg : 0 ≤ epsChk)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (conditioned : |mass (weightK51 (A := A) (B := State) (N := n) (condLaw55 mu Dc67)) event -
      ∑ pc : (A → State) × PC50, (uniform pc.1 * condLaw55 mu Dc67 pc.2) * baseline pc| ≤
        (Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) :
    |mass (weightK51 (A := A) (B := State) (N := n) mu) event -
      ∑ pc : (A → State) × PC50, (uniform pc.1 * mu pc.2) * baseline pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190 := by
  rw [gap_identity] at conditioned ⊢
  exact wallet_numeric_charged67 Q1 Q2 epsChk eps_nonneg mu nu walletKeys
    (signedGap event baseline) (gap_bounded event baseline unit) conditioned

#print axioms gap_identity
#print axioms gap_bounded
#print axioms numeric_charged
end PTOP.AspisPrivacyCertificate62.AdaptiveWallet
