import AspisAdaptiveHit

/-! A finite-horizon law contract, not a discharge of production randomness.
The horizon is the campaign bound; it is not an infinite sequence assumption
on a finitely supported HonestCall.Law. The source binding is in ITEMS-7-8-9.md. -/
noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend2.InstanceLaw
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate62
open PTOP.Weighted55P PTOP.PrivacyGame
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
set_option autoImplicit false
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev OrdinalCoins (calls : Nat) := Fin calls → PC50
abbrev OrdinalTapes (calls : Nat) := Fin calls → (J57 → State)
abbrev Draw (A : Type) (calls : Nat) := (A → State) × (OrdinalCoins calls × OrdinalTapes calls)

/-- Named law assumption: independent call-level coin vectors, before
within-call duplicate rejection or any reached-event conditioning. -/
def CrossCallKeyIndependence (calls : Nat) (coinLaw : OrdinalCoins calls → ℚ)
    (mu : PC50 → ℚ) : Prop :=
  ∀ c, coinLaw c = ∏ i, mu (c i)

/-- All law premises remain explicit. Independent simulator tapes also use
jointNu62, including the key coordinate law; they are not uniform keys. -/
structure AspisLaw (A : Type) [Fintype A] (calls : Nat)
    (rho : Draw A calls → ℚ) (coinLaw : OrdinalCoins calls → ℚ)
    (simLaw : OrdinalTapes calls → ℚ) (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ) (entropy : Nat) : Prop where
  selectedKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu entropy nu
  crossCallKeyIndependence : CrossCallKeyIndependence calls coinLaw mu
  simulatorProduct : ∀ t, simLaw t = ∏ i, pw (jointNu62 nu) (t i)
  uniformOracleIndependent : ∀ z,
    rho z = uniform z.1 * (coinLaw z.2.1 * simLaw z.2.2)

def nonceKeys (pc : PC50) : Fin PTOP.CallLawPivot.K → State := fun a => pc (a,.nonce)

/-- Exact projection consumed by reserve, not the equality of whole vectors. -/
theorem nonce_projection (pc : PC50) (a : Fin PTOP.CallLawPivot.K) :
    (coinsOf50 pc a).1 = nonceKeys pc a := rfl

/-- The mathematical/source boundary: walletKey must denote the generated
public upload-account key, never a secret scalar or a supposedly uniform nonce. -/
def NoncePublicKeyRefinement (calls : Nat) (pc : OrdinalCoins calls)
    (walletKey : Fin calls → Fin PTOP.CallLawPivot.K → State) : Prop :=
  ∀ i a, nonceKeys (pc i) a = walletKey i a

/-- Cross-call overlap includes different attempt indices. Separate projections
must be used for real coins and simulator tapes in the hybrid proof. -/
def KeyOverlap {calls : Nat} (keys : Fin calls → Fin PTOP.CallLawPivot.K → State)
    (i j : Fin calls) : Prop := ∃ a b, keys i a = keys j b

/-- The exact table/coins/tapes factorization used when hard-wiring every
other ordinal and then averaging. This only exposes the retained assumptions. -/
theorem joint_factorization {A : Type} [Fintype A] {calls entropy : Nat}
    {rho : Draw A calls → ℚ} {coinLaw : OrdinalCoins calls → ℚ}
    {simLaw : OrdinalTapes calls → ℚ} {mu : PC50 → ℚ}
    {nu : CoinCoord50 → State → ℚ}
    (law : AspisLaw A calls rho coinLaw simLaw mu nu entropy) (z : Draw A calls) :
    rho z = uniform z.1 * ((∏ i, mu (z.2.1 i)) *
      (∏ i, pw (jointNu62 nu) (z.2.2 i))) := by
  rw [law.uniformOracleIndependent, law.crossCallKeyIndependence, law.simulatorProduct]

#print axioms CrossCallKeyIndependence
#print axioms AspisLaw
#print axioms nonce_projection
#print axioms NoncePublicKeyRefinement
#print axioms joint_factorization
end ManySpend2.InstanceLaw
