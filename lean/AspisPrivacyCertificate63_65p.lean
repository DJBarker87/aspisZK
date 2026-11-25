import AspisPrivacyCertificate63_65o

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] Finset.univ Finset.sum Fintype.card

/-- The existing numerical Hit premise is replaced by the three Good
construction premises, with no extra collision charge. Dc=True is the
unconditioned support; conditioning is a separate theorem. -/
theorem hitBoundGoodDistinct65 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (h k : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu)
    (nonkey_count_added : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)).card ≤ 256)
    (key_count_added : ((Finset.univ : Finset CoinCoord50).filter isKey).card ≤ k)
    (stable_good_added : StableGood65 s0 store publish0 Dc actual ext)
    (selected_cover_good_added : SelectedCoverGood65 s0 store publish0 Dc actual)
    (address_only_good_added : AddressOnlyGood65 s0 store publish0 Dc
      (selectedCoins63 actual) (selectedSlots63 actual)) :
    NumericalHitGoodDistinct65 s0 store publish0 Dc d mu h k := by
  have bounded := roundBoundGood65 s0 store publish0 Dc d actual ext isKey mu nu h k
    walletKeys_added nonkey_count_added key_count_added stable_good_added selected_cover_good_added address_only_good_added
  have combined := (hitMassGoodFinite65 s0 store publish0 Dc d mu nu isKey h walletKeys_added).le.trans bounded
  unfold NumericalHitGoodDistinct65
  convert combined using 1
  apply mass_event_any65
  intro v
  unfold GoodSpace65
  tauto

#print axioms hitBoundGoodDistinct65
end PTOP.AspisPrivacyCertificate62
