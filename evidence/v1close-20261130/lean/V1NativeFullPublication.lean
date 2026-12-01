import V1FullPublication

noncomputable section
open Classical
set_option pp.fullNames true
set_option autoImplicit false
namespace V1Close.FixedPayment
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleProgramOps AspisV8R19.MemoizedProgramLaw
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.PrivacyGame.Chain
open PTOP.Satisfier PTOP.Satisfier.Payment
attribute [local irreducible] call withCoins50 gameTree62 nativeEmitX62

/-- Direct native-model emission, with no successful-run existence assumed.
The support encoder retains all fields whenever that run publishes. -/
theorem native_publication_decodes (pc : PC50) (H : ↥(AD57 call initialStore) → State)
    (k : Fin 8) (p : Publication) (log : List (Bytes × State))
    (h : nativeEmitX62 (withCoins50 call pc) id (fun b => H (enc57 call initialStore b))
      (eval (nativeLabelHash36s (fun b => H (enc57 call initialStore b)))
        (guarded33 (withCoins50 call pc) initialStore)) = .inr (some (k,(p,log)))) :
    (fullPublish p).val = p := by
  apply real_publication_decodes pc H k p log
  rw [native_game_real63]
  exact h

#print axioms native_publication_decodes
end V1Close.FixedPayment
