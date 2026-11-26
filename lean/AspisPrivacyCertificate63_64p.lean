import AspisPrivacyCertificate63_64j
import AspisPrivacyCertificate63t12

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate55bP PTOP.AspisPrivacyCertificate55fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Numerical Hit with the concrete consumption-filtered inventory and its
cover supplied internally. ADDED stable_added and address_only_added are the
two remaining construction inputs at THIS candidate. Input-validity, wallet
product and coordinate-count premises retain their named ADDED labels. -/
theorem hitBound64_consumed {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (isKey : CoinCoord50 → Prop) (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (h k : Nat)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu)
    (nonkey_count_added : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)).card ≤ 256)
    (key_count_added : ((Finset.univ : Finset CoinCoord50).filter isKey).card ≤ k)
    (stable_added : StableRemaining62 s0 store (consumedInventory64 s0 store publish0) ext)
    (address_only_added : AddressOnlyRemaining62 s0 store publish0
      (selectedCoins63 (consumedInventory64 s0 store publish0))
      (selectedSlots63 (consumedInventory64 s0 store publish0))) :
    NumericalHit62 s0 store publish0 d mu h k :=
  hitBound63 s0 store publish0 d (consumedInventory64 s0 store publish0) ext isKey mu nu h k
    walletKeys_added nonkey_count_added key_count_added stable_added
    (selectedCover_consumed64 s0 store publish0 guard_added c2width_added) address_only_added

#print axioms hitBound64_consumed
end PTOP.AspisPrivacyCertificate62
