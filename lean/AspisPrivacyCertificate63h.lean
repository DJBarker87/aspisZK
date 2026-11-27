import AspisPrivacyCertificate63r
import AspisPrivacyCertificate62v5
import AspisPrivacyCertificate62t22
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate55bP
open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] Finset.univ Finset.sum Fintype.card

/-- Conditional Hit supplier for the existing trace-selected finite game.
The ADDED named structural and transport premises are the remaining code
obligations, not an adopted row or an asserted native-call identification. -/
theorem hitBound63_of_remaining {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (h k : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu)
    (nonkey_count_added : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)).card ≤ 256)
    (key_count_added : ((Finset.univ : Finset CoinCoord50).filter isKey).card ≤ k)
    (stable_added : StableRemaining62 s0 store actual ext)
    (selected_cover_added : SelectedCoverRemaining62 s0 store publish0 actual)
    (address_only_added : AddressOnlyRemaining62 s0 store publish0
      (selectedCoins63 actual) (selectedSlots63 actual))
    (raw_transport_added : HitTransportRemaining62 s0 store publish0
      (rawObserver62 s0 store publish0 d) mu nu) :
    NumericalHit62 s0 store publish0 d mu h k := by
  have finite := hitTransportFinite_of_raw62 s0 store publish0 d mu nu raw_transport_added
  have bounded := roundBound63 s0 store publish0 d actual ext isKey mu nu h k
    walletKeys_added nonkey_count_added key_count_added stable_added selected_cover_added address_only_added
  have combined := finite.trans bounded
  unfold NumericalHit62
  convert combined using 1
  exact mass_fintype_congr62 _ _ _ _

#print axioms hitBound63_of_remaining
end PTOP.AspisPrivacyCertificate62
