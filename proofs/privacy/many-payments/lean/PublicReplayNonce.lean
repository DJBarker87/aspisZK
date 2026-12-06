import PublicBindingNonce
import AspisPublicationRecord
import HonestCallInterface
import ComposeWidths35P

noncomputable section
open Classical
namespace ManySpend.PublicSampler
open PTOP.ComposeReplayX PTOP.ComposeWidths35P PTOP.ComposeChallenge40P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Fixed PVSim PVSim.Causal PVSim.Prelude
set_option autoImplicit false
attribute [local instance] Classical.propDecidable Classical.decEq

def replayNonce (log : List (Bytes × State)) : State :=
  match log.reverse with
  | [] => zero
  | e::_ => bindingNonce e.1

/-- The complete model observation already determines the published nonce.
An after-phase observer therefore need not receive the selected private coins
merely to form the verifier-consumed wire record. -/
theorem replayNonce_replayLogX (x : AspisRR.Public) (p : Publication) (variant : AspisV8R19.DuplexFrames.Byte)
    (pv nonce : State) (tc : Reader40) (tr : Block33 → Nat → State) :
    replayNonce (replayLogX x p variant pv nonce tc tr) = nonce := by
  simp [replayNonce,replayLogX,headReadsX,List.reverse_append,bindingNonce_address]

/-- Observer-side wire projection uses only the statement and raw observation. -/
def observedWireReply (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) :
    Observation31 (Publication × List (Bytes × State)) →
      HonestCall.Reply ManySpend2.AspisPublication.Publication
  | .inr (some (_,p)) => some (ManySpend2.AspisPublication.wire serialize x p.1 (replayNonce p.2))
  | _ => none

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.binding_nonce
#print axioms ManySpend.PublicSampler.bindingNonce_address
#print axioms ManySpend.PublicSampler.replayNonce_replayLogX
