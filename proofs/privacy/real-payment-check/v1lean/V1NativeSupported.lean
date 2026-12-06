import AspisPrivacyCertificate63g20

noncomputable section
open Classical
namespace V1Close
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames
open PTOP.PrivacyGame.Chain
set_option autoImplicit false
attribute [local irreducible] nativeEmitX62 withCoins50 guarded33 gameTree62

theorem native_observation_supported {C D Pi : Type} (s : CallInputs21 C D)
    (store : Store) (publish0 : Publication → Pi) (c : PC50) (h : ↥(AD57 s store) → State) :
    nativeEmitX62 (withCoins50 s c) publish0 (fun b => h (enc57 s store b))
      (eval (nativeLabelHash36s (fun b => h (enc57 s store b)))
        (guarded33 (withCoins50 s c) store)) ∈ observationSupport62 s store publish0 := by
  rw [← native_game_real63]
  exact real_supported62 s store publish0 c h

#print axioms native_observation_supported
end V1Close
