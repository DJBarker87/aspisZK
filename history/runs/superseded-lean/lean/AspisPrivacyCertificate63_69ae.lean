import AspisPrivacyCertificate63_69ad

noncomputable section
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] nativeG063 Finset.sum mass weightK51
set_option autoImplicit false

/-- The exact charged native experiment inequality, with the fixed numeric
expression. This is a proposition abbreviation, not an adopted row. -/
@[irreducible] def NativeWalletConclusion69 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s store) State (Obs62 s store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (epsChk : ℚ)
    (baseline : ((↥(AD57 s store) → State) × PC50) → ℚ) : Prop :=
    |mass (weightK51 (A := ↥(AD57 s store)) (B := State) (N := 28427056) mu)
      (fun v => nativeG063 s store publish0 d v = true) -
      ∑ pc : (↥(AD57 s store) → State) × PC50, (uniform pc.1 * mu pc.2) * baseline pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) +
        56/(2 : ℚ)^190

theorem native_wallet_conclusion69 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s store) State (Obs62 s store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (NK NR : Finset CoinCoord50) (epsChk : ℚ) (eps_nonnegative_added : 0 ≤ epsChk)
    (baseline : ((↥(AD57 s store) → State) × PC50) → ℚ)
    (baseline_unit_added : ∀ pc, 0 ≤ baseline pc ∧ baseline pc ≤ 1)
    (nonkey_count_added : NK.card ≤ 264) (key_count_added : NR.card ≤ 8)
    (conclusion_added : NativePrivacyConclusionDistinct63 s store publish0 d mu Dc67 delta190_63
      190 8 NK NR epsChk baseline) :
    NativeWalletConclusion69 s store publish0 d mu epsChk baseline := by
  unfold NativeWalletConclusion69
  exact native_wallet_charged69 s store publish0 d mu nu walletKeys_added NK NR epsChk
    eps_nonnegative_added baseline baseline_unit_added nonkey_count_added key_count_added conclusion_added

#print axioms native_wallet_conclusion69
end PTOP.AspisPrivacyCertificate62
