import V1PublicI52
import AspisPrivacyCertificate62u3

noncomputable section
open Classical
namespace V1Close
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local irreducible] PTOP.ComposeReplayX.replayLogX

/-- A complete native observation uses only public input, call variant and
fresh attempt nonces from the call record once the labelled result is fixed. -/
theorem nativeEmit_inputs {C D Pi : Type} (s0 s1 : CallInputs21 C D)
    (hp : s0.publicInput = s1.publicInput) (hv : s0.variant = s1.variant)
    (hc : ∀ k, k < 8 → (s0.data k).coins.1 = (s1.data k).coins.1)
    (publish0 : Publication → Pi) (H : Hash) (r : Trace62 × CallResult21) :
    nativeEmitX62 s0 publish0 H r = nativeEmitX62 s1 publish0 H r := by
  unfold nativeEmitX62
  cases r.2.outcome with
  | invalidPublic => rfl
  | invalidVariant => rfl
  | exhausted => rfl
  | terminal tag => rfl
  | published k p =>
    split
    · rename_i hk
      rw [hp, hv, hc k hk]
    · rfl

theorem canonicalCall_nativeEmit {C D Pi : Type} (s : CallInputs21 C D)
    (pc : PC50) (publish0 : Publication → Pi) (H : Hash) (r : Trace62 × CallResult21) :
    nativeEmitX62 (withCoins50 (canonicalCall s) pc) publish0 H r =
      nativeEmitX62 (withCoins50 s pc) publish0 H r := by
  apply nativeEmit_inputs _ _ rfl rfl
  intro k hk
  rw [withCoins_publicCoins _ pc k hk, withCoins_publicCoins _ pc k hk]

/-- Both the emitted publication and replay log are preserved, on every hash
and every outcome. This is before finite-support encoding or observer lifting. -/
theorem canonicalCall_native {C D Pi : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (pc : PC50) (st : Store) (publish0 : Publication → Pi) (H : Hash) :
    nativeEmitX62 (withCoins50 (canonicalCall s) pc) publish0 H
      (eval (nativeLabelHash36s H) (guarded33 (withCoins50 (canonicalCall s) pc) st)) =
    nativeEmitX62 (withCoins50 s pc) publish0 H
      (eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) st)) := by
  rw [canonicalCall_guarded s hs pc st, canonicalCall_nativeEmit]

#print axioms nativeEmit_inputs
#print axioms canonicalCall_nativeEmit
#print axioms canonicalCall_native
end V1Close
