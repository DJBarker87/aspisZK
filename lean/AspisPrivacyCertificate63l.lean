import AspisPrivacyCertificate62u2
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The joint law retains the existing ADDED wallet product-law premise. -/
theorem jointNu_nonneg63 (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (isKey : CoinCoord50 → Prop) (h : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu) :
    ∀ j a, 0 ≤ jointNu62 nu j a := by
  intro j a
  cases j with
  | inl i => exact one_div_nonneg.mpr (Nat.cast_nonneg _)
  | inr cn => exact walletKeys_added.nonneg cn a

theorem jointNu_total63 (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (isKey : CoinCoord50 → Prop) (h : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu) :
    ∀ j, ∑ a, jointNu62 nu j a = 1 := by
  intro j
  cases j with
  | inl i => exact sum_uniform51 (X := State)
  | inr cn => exact walletKeys_added.total cn

theorem jointNu_atom63 (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (isKey : CoinCoord50 → Prop) (h : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu) :
    ∀ j a, jointNu62 nu j a ≤
      if keyCoord62 isKey j then 1 / (2 : ℚ)^h else 1 / (2 : ℚ)^256 := by
  have width : (Fintype.card State : ℚ) = (2 : ℚ)^256 := by
    rw [class_width50,Nat.cast_pow,Nat.cast_ofNat]
  intro j a
  cases j with
  | inl i => norm_num [keyCoord62,jointNu62,uniform,State]
  | inr cn =>
    by_cases hk : isKey cn
    · simpa [keyCoord62,jointNu62,hk] using walletKeys_added.keyBound cn hk a
    · have core := walletKeys_added.coinUniform cn hk a
      norm_num [keyCoord62,jointNu62,hk,State] at core ⊢
      exact core

#print axioms jointNu_nonneg63
#print axioms jointNu_total63
#print axioms jointNu_atom63
end PTOP.AspisPrivacyCertificate62
