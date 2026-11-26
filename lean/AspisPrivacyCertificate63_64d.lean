import ComposeReplayXc
import AspisPrivacyCertificate56aP

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate56aP
open PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- A pure reader for the nonce disclosed by the final binding replay pair. -/
def replayNonce64 (l : List (Bytes × State)) : Option State :=
  l.getLast?.map fun e => stateAt56 e.1 bindingNonceOff56

/-- The exact replay itself exposes the published nonce. No entropy or
collision-freedom hypothesis is required. -/
theorem replayNonce_replay64 (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (tc : Reader40) (tr : Block33 → Nat → State) :
    replayNonce64 (replayLogX x p variant pv nonce tc tr) = some nonce := by
  simp [replayNonce64, replayLogX, headReadsX, binding_nonce_read56]

/-- Equal emitted replay lists force equal nonces even when the other
publication and transcript arguments differ. ADDED replay_added names equality. -/
theorem replay_nonce_injective64 (x y : AspisRR.Public) (p q : Publication)
    (variant variant' : PVSim.Prelude.Byte) (pv pv' nonce nonce' : State)
    (tc tc' : Reader40) (tr tr' : Block33 → Nat → State)
    (replay_added : replayLogX x p variant pv nonce tc tr =
      replayLogX y q variant' pv' nonce' tc' tr') : nonce = nonce' := by
  have h := congrArg replayNonce64 replay_added
  rw [replayNonce_replay64, replayNonce_replay64] at h
  exact Option.some.inj h

#print axioms replayNonce_replay64
#print axioms replay_nonce_injective64
end PTOP.AspisPrivacyCertificate62
