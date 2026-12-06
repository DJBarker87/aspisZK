import ComposeInstance42P

noncomputable section
open Classical
namespace V1Close
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P

/-- A secret can be captured by a call-record callback. No witness bytes are
added to the callback's argument type. This is the unrestricted interface. -/
def secretGuardCall {C D : Type} (s : CallInputs21 C D) (secret : Bool) : CallInputs21 C D :=
  { s with arith4 := { s.arith4 with extraMaskOk := fun _ => !secret } }

theorem source_gate_reads_secret {C D : Type} (s : CallInputs21 C D)
    (secret : Bool) (c : ControlChallenges32) :
    (sourceGates32 (secretGuardCall s secret)).extraMask9 c = !secret := rfl

theorem source_gate_distinguishes {C D : Type} (s : CallInputs21 C D)
    (c : ControlChallenges32) :
    (sourceGates32 (secretGuardCall s false)).extraMask9 c ≠
      (sourceGates32 (secretGuardCall s true)).extraMask9 c := by
  change true ≠ false
  decide

/-- Isolate the pure rendering core: the bit is used, not merely passed on.
This does not assume that a specific full protocol run publishes. -/
def controlGates (secret : Bool) : Gates32 Unit :=
  ⟨fun _ => !secret, fun _ => true, fun _ => true, fun _ => true, fun _ => true⟩

def readyEnvironment : Environment32 Unit := ⟨fun _ => none, fun _ => true, fun _ => true⟩

theorem render_accepts :
    render32 readyEnvironment (controlGates false) (fun (_ : Unit) (_ : Unit) => ())
      () () () (some (some ())) = .inr (some ()) := rfl

theorem render_refuses :
    render32 readyEnvironment (controlGates true) (fun (_ : Unit) (_ : Unit) => ())
      () () () (some (some ())) = .inr none := rfl

#print axioms source_gate_reads_secret
#print axioms source_gate_distinguishes
#print axioms render_accepts
#print axioms render_refuses
end V1Close
