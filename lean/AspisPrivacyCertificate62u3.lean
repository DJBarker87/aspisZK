import AspisPrivacyCertificate62p3
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The native trace's reader for the block and ordinal of one attempt. -/
def nativeReader62 (es : Trace62) (k : Nat) (block : Block33) (ordinal : Nat) : State :=
  ((es.find? (fun e => decide (e.1.1 = (k,block,ordinal)))).map Prod.snd).getD zero

/-- A direct X observation of the original native trace. This is a target
binding to confirm from the block/ordinal readers, not an adopted output row. -/
def nativeEmitX62 {C D Pi : Type} (s : CallInputs21 C D) (publish0 : Publication → Pi)
    (H : Hash) (r : Trace62 × CallResult21) : Observation31 (Pi × List (Bytes × State)) :=
  match r.2.outcome with
  | .terminal tag => .inl tag
  | .published k p => if hk : k < CallLawPivot.K then
      .inr (some (⟨k,hk⟩,(publish0 p,
        replayLogX s.publicInput p s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
          (nativeReader62 r.1 k) (nativeReader62 r.1 k)))) else .inr none
  | _ => .inr none

/-- OPEN exact real-oracle emission identity. The compiled role-run identity
`role_extended_output62` has Glob38; this proposition also covers native real
oracles outside that hypothesis. LEAD TO CONFIRM the reader binding above. -/
def RealEmissionRemaining62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (c : PC50) (H : Hash),
    let s := withCoins50 s0 c
    let r := eval (nativeLabelHash36s H) (guarded33 s store)
    emit62 s publish0 r = nativeEmitX62 s publish0 H r

#print axioms nativeReader62
#print axioms nativeEmitX62
#print axioms RealEmissionRemaining62
end PTOP.AspisPrivacyCertificate62
