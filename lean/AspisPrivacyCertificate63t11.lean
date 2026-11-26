import AspisPrivacyCertificate63t10
import AspisPrivacyCertificate62t4
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] Finset.univ Finset.sum Fintype.card

/-- The finite observation layer retains the exact raw Hit transport.
ADDED `walletKeys_added` remains wallet key generation. -/
theorem hitTransportFinite63 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (isKey : CoinCoord50 → Prop) (h : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu) :
    HitTransportFiniteRemaining62 s0 store publish0 d mu nu :=
  hitTransportFinite_of_raw62 s0 store publish0 d mu nu
    (hitTransport63 s0 store publish0 (rawObserver62 s0 store publish0 d) mu nu isKey h walletKeys_added)

#print axioms hitTransportFinite63
end PTOP.AspisPrivacyCertificate62
